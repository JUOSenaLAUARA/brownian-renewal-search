import Identification
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace BrownianSearch
noncomputable section

abbrev normal := gaussianReal 0 1

/-- Folded Brownian endpoint at a positive, independent random time.
The standard normal coordinate is independent of the clock by construction. -/
def endpoint (D : ℝ) (z : Time × ℝ) : ℝ := |sqrt (2*D*z.1.val) * z.2|
def folded (D : ℝ) (μ : Measure Time) := (μ.prod normal).map (endpoint D)

private theorem endpoint_measurable (D : ℝ) : Measurable (endpoint D) := by
  unfold endpoint
  fun_prop

instance (D : ℝ) (μ : Measure Time) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (folded D μ) :=
  isProbabilityMeasure_map (endpoint_measurable D).aemeasurable

private theorem cosine_normal (u : ℝ) :
    (∫ y : ℝ, cos (u*y) ∂normal) = exp (-u^2/2) := by
  have hc := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := 1) u)
  rw [charFun_apply_real] at hc
  let f := fun y : ℝ => Complex.exp (((u*y:ℝ):ℂ)*Complex.I)
  have hi : Integrable f normal := by
    have cf : Continuous f := Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    apply (integrable_const (μ := normal) (1:ℝ)).mono' cf.aestronglyMeasurable
    exact ae_of_all _ (fun y => (Complex.norm_exp_ofReal_mul_I _).le)
  have h := integral_re hi
  change (∫ y, (f y).re ∂normal) = (∫ y, f y ∂normal).re at h
  simp only [f, Complex.exp_ofReal_mul_I_re] at h
  rw [h]
  convert hc using 1
  · simp [Complex.ofReal_mul]
  · simp [← Complex.ofReal_pow, Complex.exp_re, neg_div]

theorem folded_cosine (μ : Measure Time) [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D)
    (u : ℝ) : (∫ y, cos (u*y) ∂folded D μ) = ∫ t, exp (-(D*u^2*t.val)) ∂μ := by
  have mc : Continuous (fun y : ℝ => cos (u*y)) := by fun_prop
  rw [folded, integral_map (endpoint_measurable D).aemeasurable mc.aestronglyMeasurable]
  have hi : Integrable (fun z : Time × ℝ => cos (u * endpoint D z)) (μ.prod normal) := by
    apply (integrable_const (μ := μ.prod normal) (1:ℝ)).mono'
      (mc.measurable.comp (endpoint_measurable D)).aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using abs_cos_le_one (u*endpoint D z)
  rw [integral_prod _ hi]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  have e (y : ℝ) : cos (u * endpoint D (t,y)) = cos ((u*sqrt (2*D*t.val))*y) := by
    unfold endpoint
    dsimp only
    by_cases h : 0 ≤ sqrt (2*D*t.val)*y
    · rw [abs_of_nonneg h, mul_assoc u]
    · rw [abs_of_neg (lt_of_not_ge h), mul_neg, Real.cos_neg, mul_assoc u]
  simp_rw [e]
  rw [cosine_normal, mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) t.property.le)]
  congr 1
  ring

/-- The folded endpoint law identifies the entire distribution of the clock. -/
theorem clock_of_folded {D : ℝ} (hD : 0 < D) (μ ν : Measure Time)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : folded D μ = folded D ν) :
    μ = ν := by
  apply clock_laplace_unique
  intro n
  let u := sqrt ((n:ℝ)/D)
  have hu : D*u^2 = n := by
    rw [show u^2 = (n:ℝ)/D from Real.sq_sqrt (by positivity)]
    field_simp
  have eq := congrArg (fun ρ : Measure ℝ => ∫ y, cos (u*y) ∂ρ) h
  simpa only [folded_cosine μ hD u, folded_cosine ν hD u, hu] using eq

/-- For positive thresholds the folded-normal survival function is the
one-excursion hit profile obtained by Brownian reflection. -/
theorem clock_of_hit_tails {D : ℝ} (hD : 0 < D) (μ ν : Measure Time)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x > (0:ℝ), folded D μ (Ioi x) = folded D ν (Ioi x)) : μ = ν := by
  apply clock_of_folded hD μ ν
  apply Measure.ext_of_Iic
  intro x
  by_cases hx : 0 < x
  · rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _), h x hx]
    simp
  · have zero (ρ : Measure Time) [IsProbabilityMeasure ρ] : folded D ρ (Iic x) = 0 := by
      rw [folded, Measure.map_apply (endpoint_measurable D) measurableSet_Iic]
      have hg : normal ({0} : Set ℝ) = 0 :=
        gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
      have hz : (ρ.prod normal) (univ ×ˢ ({0} : Set ℝ)) = 0 := by simp [hg]
      apply measure_mono_null _ hz
      intro z hz
      change |sqrt (2*D*z.1.val)*z.2| ≤ x at hz
      have hs : 0 < sqrt (2*D*z.1.val) := sqrt_pos.2 (mul_pos (by positivity) z.1.property)
      exact ⟨mem_univ _, (mul_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (hz.trans (le_of_not_gt hx)) (abs_nonneg _)))).resolve_left hs.ne'⟩
    rw [zero μ, zero ν]

end
end BrownianSearch
#print axioms BrownianSearch.clock_of_hit_tails
