import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Real Set Filter Polynomial
open scoped Topology
namespace BrownianSearch
noncomputable section
abbrev UnitSegment := Icc (0:ℝ) 1

/-- The integer samples of the Laplace transform are Hausdorff moments after
the substitution u=exp(-t). Polynomials are dense on the closed unit interval. -/
theorem compact_moments_determine (μ ν : Measure UnitSegment)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (moments : ∀ n : ℕ, (∫ u, u.val^n ∂μ) = ∫ u, u.val^n ∂ν) : μ = ν := by
  have int (ρ : Measure UnitSegment) [IsProbabilityMeasure ρ] {f : UnitSegment → ℝ}
      (h : Continuous f) : Integrable f ρ := by
    simpa using h.continuousOn.integrableOn_compact (μ := ρ) isCompact_univ
  have polynomial (p : ℝ[X]) :
      (∫ u : UnitSegment, p.eval u.val ∂μ) = ∫ u : UnitSegment, p.eval u.val ∂ν := by
    have expand (ρ : Measure UnitSegment) [IsProbabilityMeasure ρ] :
        (∫ u : UnitSegment, p.eval u.val ∂ρ) =
        ∑ n ∈ p.support, p.coeff n * (∫ u : UnitSegment, u.val^n ∂ρ) := by
      simp_rw [Polynomial.eval_eq_sum, Polynomial.sum]
      rw [integral_finset_sum _ (fun n _ => int ρ (by fun_prop))]
      simp only [integral_const_mul]
    rw [expand μ, expand ν]
    simp_rw [moments]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  let δ := |(∫ u, f u ∂μ) - ∫ u, f u ∂ν| / 3
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap δ hd
  have close (ρ : Measure UnitSegment) [IsProbabilityMeasure ρ] :
      |(∫ u : UnitSegment, p.eval u.val ∂ρ) - ∫ u, f u ∂ρ| ≤ δ := by
    rw [← integral_sub (int ρ (by fun_prop)) (int ρ f.continuous), ← Real.norm_eq_abs]
    have hh := norm_integral_le_of_norm_le_const (μ := ρ) (C := δ)
      (f := fun u : UnitSegment => p.eval u.val - f u) (ae_of_all _ fun u =>
      ((p.toContinuousMapOn _ - f.toContinuousMap).norm_coe_le_norm u).trans hp.le)
    simpa using hh
  have a := abs_le.mp (close μ)
  have b := abs_le.mp (close ν)
  rw [polynomial p] at a
  dsimp [δ] at *
  rcases le_total (∫ u, f u ∂ν) (∫ u, f u ∂μ) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at *
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at *
    linarith

abbrev Time := Ioi (0:ℝ)
def encodeTime (t : Time) : UnitSegment :=
  ⟨exp (-t.val), (exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr t.property.le)⟩

theorem clock_laplace_unique (μ ν : Measure Time) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n : ℕ, (∫ t, exp (-(n*t.val)) ∂μ) = ∫ t, exp (-(n*t.val)) ∂ν) : μ = ν := by
  have me : Measurable encodeTime := by unfold encodeTime; fun_prop
  have mi : Function.Injective encodeTime := by
    intro x y he
    have eq := congrArg Subtype.val he
    exact Subtype.ext (neg_inj.mp (Real.exp_injective eq))
  letI : StandardBorelSpace Time := (measurableSet_Ioi (a := (0:ℝ))).standardBorel
  have emb := Measurable.measurableEmbedding me mi
  suffices eq : μ.map encodeTime = ν.map encodeTime by
    simpa only [emb.comap_map] using congrArg (Measure.comap encodeTime) eq
  letI := isProbabilityMeasure_map me.aemeasurable (μ := μ)
  letI := isProbabilityMeasure_map me.aemeasurable (μ := ν)
  apply compact_moments_determine
  intro n
  have mc : Continuous (fun u : UnitSegment => u.val^n) := continuous_subtype_val.pow _
  rw [integral_map me.aemeasurable mc.aestronglyMeasurable,
    integral_map me.aemeasurable mc.aestronglyMeasurable]
  simpa only [encodeTime, ← Real.exp_nat_mul, mul_neg] using h n

end
end BrownianSearch
#print axioms BrownianSearch.clock_laplace_unique
