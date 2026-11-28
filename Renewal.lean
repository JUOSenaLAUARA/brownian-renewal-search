import BrownianSearch

open MeasureTheory Measure Filter Set
open scoped ENNReal
namespace BrownianSearch
noncomputable section

/-- Sum costs over all attempts. The nth attempt is reached after n failures. -/
theorem renewal_series (s b : ℝ≥0∞) (hs : s ≤ 1) :
    (∑' n : ℕ, (1-s)^n * b) = b / s := by
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hs,
    div_eq_mul_inv, mul_comm]

/-- Averaging the fixed-time Green identity over arbitrary reset durations,
including clock laws with infinite mean. All integrals here are nonnegative. -/
theorem mix_green {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (ρ : Measure T) (μ : Measure X) [SFinite ρ] [SFinite μ]
    (F : T → X → ℝ≥0∞) (K : X → ℝ≥0∞)
    (mF : Measurable (Function.uncurry F)) (mK : Measurable K) :
    (∫⁻ t, ∫⁻ y, K y * F t y ∂μ ∂ρ) = ∫⁻ y, K y * (∫⁻ t, F t y ∂ρ) ∂μ := by
  have mm : Measurable (Function.uncurry (fun t y => K y * F t y)) :=
    (mK.comp measurable_snd).mul mF
  rw [lintegral_lintegral_swap mm.aemeasurable]
  apply lintegral_congr
  intro y
  exact lintegral_const_mul _ (mF.comp (measurable_id.prodMk measurable_const))

/-- Integrating the renewal quotient gives exactly the pair cost of the model. -/
theorem renewal_objective {X : Type*} [MeasurableSpace X] (M : Model X)
    (μ : Measure X) [SFinite μ] :
    (∫⁻ x, ENNReal.ofReal ((M.h x)^2) *
      ((∫⁻ y, ENNReal.ofReal (M.K (x,y) * M.f y) ∂μ) / ENNReal.ofReal (M.f x)) ∂μ) =
    Model.total μ M.cost := by
  unfold Model.total
  have mc : Measurable M.cost := by
    unfold Model.cost
    have := M.mK; have := M.mh; have := M.mf
    fun_prop
  rw [lintegral_prod _ mc.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro x
  rw [show ∀ (a b c : ℝ≥0∞), a*(b/c) = (a/c)*b by intros; simp only [div_eq_mul_inv]; ac_rfl]
  rw [← ENNReal.ofReal_div_of_pos (M.posF x), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (M.posF x).le)]
  unfold Model.cost
  congr 1
  ring

/-- Green-reduced cost of a reset search with an explicit duration measure.
The two input identities specify the one-excursion probability and cost for
deterministic reset times; the conclusion concerns the full renewal series. -/
theorem clock_lower_bound {T : Type*} [MeasurableSpace T] (ρ : Measure T) [IsProbabilityMeasure ρ]
    (μ : Measure Distance) [SFinite μ] {D : ℝ} (hD : 0 < D)
    (p f : Distance → ℝ) (mp : Measurable p) (mf : Measurable f)
    (pf : ∀ x, 0 < f x) (hf1 : ∀ x, f x ≤ 1)
    (F : T → Distance → ℝ≥0∞) (mF : Measurable (Function.uncurry F))
    (b : T → Distance → ℝ≥0∞)
    (hits : ∀ x, ∫⁻ t, F t x ∂ρ = ENNReal.ofReal (f x))
    (fixed : ∀ t x, b t x = ∫⁻ y, ENNReal.ofReal (min x.val y.val / D) * F t y ∂μ) :
    ENNReal.ofReal D⁻¹ * (∫⁻ z : ℝ, (∫⁻ x, slice (fun y => Real.sqrt (p y)) z x ∂μ)^2) ≤
    ∫⁻ x, ENNReal.ofReal ((Real.sqrt (p x))^2) *
      (∑' n : ℕ, (1-∫⁻ t, F t x ∂ρ)^n * (∫⁻ t, b t x ∂ρ)) ∂μ := by
  let M := halfLine D hD p f mp mf pf
  apply (brownian_lower_bound μ hD p f mp mf pf).trans
  rw [← renewal_objective M μ]
  apply le_of_eq
  apply lintegral_congr
  intro x
  rw [hits, renewal_series _ _ (by simpa using ENNReal.ofReal_le_ofReal (hf1 x))]
  congr 2
  simp_rw [fixed]
  rw [mix_green ρ μ F _ mF (by fun_prop)]
  simp_rw [hits]
  apply lintegral_congr
  intro y
  exact ENNReal.ofReal_mul (div_nonneg (le_min x.property.le y.property.le) hD.le)

end
end BrownianSearch
#print axioms BrownianSearch.clock_lower_bound
