import Green
import Lomax

open MeasureTheory Real Set Filter
open scoped ENNReal
namespace BrownianSearch
noncomputable section

abbrev Distance := Set.Ioi (0 : ℝ)

/-- Positive half-line distances allow a strictly positive Green kernel everywhere. -/
def halfLine (D : ℝ) (hD : 0 < D) (p f : Distance → ℝ) (mp : Measurable p)
    (mf : Measurable f) (pf : ∀ x, 0 < f x) : Model Distance where
  K := fun z => min (z.1 : ℝ) (z.2 : ℝ) / D
  h := fun x => sqrt (p x)
  f := f
  mK := by fun_prop
  mh := by fun_prop
  mf := mf
  posK := fun z => div_pos (lt_min z.1.property z.2.property) hD
  nonnegH := fun _ => sqrt_nonneg _
  posF := pf
  symm := fun _ _ => by dsimp; rw [min_comm]

/-- Square-root mass above level z, extended by zero for z ≤ 0. -/
def slice (h : Distance → ℝ) (z : ℝ) (x : Distance) : ℝ≥0∞ :=
  if 0 < z ∧ z < x.val then ENNReal.ofReal (h x) else 0

theorem square_tail (μ : Measure Distance) [SFinite μ] (h : Distance → ℝ)
    (mh : Measurable h) :
    (∫⁻ q : Distance × Distance,
      ENNReal.ofReal (min q.1.val q.2.val) * (ENNReal.ofReal (h q.1)*ENNReal.ofReal (h q.2))
        ∂μ.prod μ) =
    ∫⁻ z : ℝ, (∫⁻ x, slice h z x ∂μ)^2 := by
  let H (q : Distance × Distance) (z : ℝ) := slice h z q.1 * slice h z q.2
  have mSlice : Measurable (fun u : ℝ × Distance => slice h u.1 u.2) := by
    unfold slice
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_subtype_coe.comp measurable_snd))
    · fun_prop
    · fun_prop
  have mH : Measurable (Function.uncurry H) := by
    exact (mSlice.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (mSlice.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have inner (q : Distance × Distance) :
      (∫⁻ z, H q z) = ENNReal.ofReal (min q.1.val q.2.val) *
      (ENNReal.ofReal (h q.1)*ENNReal.ofReal (h q.2)) := by
    have e : H q = (Ioo 0 (min q.1.val q.2.val)).indicator
        (fun _ => ENNReal.ofReal (h q.1)*ENNReal.ofReal (h q.2)) := by
      funext z
      simp only [H, slice, indicator, mem_Ioo, lt_min_iff]
      split_ifs <;> first | rfl | simp_all
    rw [e, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero, mul_comm]
  simp_rw [← inner]
  rw [lintegral_lintegral_swap mH.aemeasurable]
  apply lintegral_congr
  intro z
  have ms : Measurable (slice h z) := mSlice.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_prod_mul ms.aemeasurable ms.aemeasurable).trans (sq _).symm

theorem brownian_lower_bound (μ : Measure Distance) [SFinite μ] {D : ℝ} (hD : 0 < D)
    (p f : Distance → ℝ) (mp : Measurable p) (mf : Measurable f) (pf : ∀ x, 0 < f x) :
    ENNReal.ofReal D⁻¹ * (∫⁻ z : ℝ, (∫⁻ x, slice (fun y => sqrt (p y)) z x ∂μ)^2) ≤
    Model.total μ (halfLine D hD p f mp mf pf).cost := by
  let M := halfLine D hD p f mp mf pf
  rw [← square_tail μ (fun y => sqrt (p y)) (Real.continuous_sqrt.measurable.comp mp),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (M.lower_bound μ)
  apply lintegral_mono
  intro q
  dsimp [M, Model.base, halfLine]
  rw [div_eq_mul_inv]
  have hk : (0:ℝ) ≤ min q.1.val q.2.val := le_min q.1.property.le q.2.property.le
  have hd := inv_nonneg.mpr hD.le
  simp only [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hk hd) (sqrt_nonneg _)),
    ENNReal.ofReal_mul (mul_nonneg hk hd), ENNReal.ofReal_mul hk]
  exact le_of_eq (by ac_rfl)

/-- Global optimality of the gamma-mixture hit profile for the Lomax density
in scaled coordinates, as a comparison with any positive measurable profile. -/
theorem lomax_optimal (μ : Measure Distance) [SFinite μ] {D a α : ℝ}
    (hD : 0 < D) (ha : 0 < a) (hα : 1/2 < α) (f : Distance → ℝ)
    (mf : Measurable f) (pf : ∀ x, 0 < f x) :
    let g := fun x : Distance => (a / (a + x.val)) ^ α
    let p := fun x : Distance => ((2*α-1)/a)*g x^2
    Model.total μ (fun z : Distance × Distance =>
      min z.1.val z.2.val / D * p z.1 * g z.2 / g z.1) ≤
    Model.total μ (fun z : Distance × Distance =>
      min z.1.val z.2.val / D * p z.1 * f z.2 / f z.1) := by
  intro g p
  have mg : Measurable g := by dsimp [g]; fun_prop
  have pg (x : Distance) : 0 < g x := by
    have := x.property
    exact Real.rpow_pos_of_pos (div_pos ha (add_pos ha x.property)) _
  have mp : Measurable p := by dsimp [p]; fun_prop
  have hscale : 0 ≤ (2*α-1)/a := div_nonneg (by linarith) ha.le
  have pp (x : Distance) : 0 ≤ p x := mul_nonneg hscale (sq_nonneg _)
  let A := halfLine D hD p g mp mg pg
  let B := halfLine D hD p f mp mf pf
  have bound : Model.total μ A.cost ≤ Model.total μ B.cost := by
    rw [A.attain μ (Real.sqrt ((2*α-1)/a)) (by
      intro x
      change Real.sqrt (((2*α-1)/a)*g x^2) = _
      rw [Real.sqrt_mul hscale, Real.sqrt_sq (pg x).le]
      rfl)]
    exact B.lower_bound μ
  change Model.total μ (fun z : Distance × Distance =>
    min z.1.val z.2.val / D * (Real.sqrt (p z.1))^2 * g z.2 / g z.1) ≤
    Model.total μ (fun z : Distance × Distance =>
    min z.1.val z.2.val / D * (Real.sqrt (p z.1))^2 * f z.2 / f z.1) at bound
  simpa only [Real.sq_sqrt (pp _)] using bound

end
end BrownianSearch

#print axioms BrownianSearch.Model.remainder
#print axioms BrownianSearch.Model.equality_iff
#print axioms BrownianSearch.brownian_lower_bound
#print axioms BrownianSearch.lomax_optimal
#print axioms BrownianSearch.gamma_profile
#print axioms BrownianSearch.lomax_integrability
#print axioms BrownianSearch.lomax_minimum_value
