import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped Topology Interval
namespace BrownianSearch

/-- Half-line Poisson equation for a deterministic reset duration. In the
search application F is the hit probability divided by diffusivity, and v=b'.
Only the right limits of b and v at the origin enter the proof. -/
theorem green_of_poisson {F b v : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (mF : ContinuousOn F (Ici 0)) (pF : ∀ y > 0, 0 ≤ F y)
    (b0 : b 0 = 0) (cb : ContinuousOn b (Ici 0)) (cv : ContinuousOn v (Ici 0))
    (db : ∀ y > 0, HasDerivAt b (v y) y) (dv : ∀ y > 0, HasDerivAt v (-F y) y)
    (edge : Tendsto v atTop (𝓝 0)) :
    (∫ y in Ioi 0, min x y * F y) = b x := by
  let g := fun y => min x y * F y
  have small : IntervalIntegrable g volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    exact ((continuous_const.min continuous_id).continuousOn.mul mF).mono
      (by rw [uIcc_of_le hx.le]; exact Icc_subset_Ici_self)
  have derivTail (y : ℝ) (hy : y ∈ Ici x) :
      HasDerivAt (fun t => -(x*v t)) (g y) y := by
    have d := ((dv y (lt_of_lt_of_le hx hy)).const_mul x).neg
    convert d using 1
    dsimp [g]
    rw [min_eq_left hy]
    ring
  have tendTail : Tendsto (fun y => -(x*v y)) atTop (𝓝 0) := by
    simpa using (edge.const_mul x).neg
  have posTail (y : ℝ) (hy : y ∈ Ioi x) : 0 ≤ g y :=
    mul_nonneg (le_min hx.le (hx.trans hy).le) (pF y (hx.trans hy))
  have large := integrableOn_Ioi_deriv_of_nonneg' derivTail posTail tendTail
  have tail := integral_Ioi_of_hasDerivAt_of_nonneg' derivTail posTail tendTail
  have left : (∫ y in (0 : ℝ)..x, g y) = (b x-x*v x) - (b 0-0*v 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
    · exact (cb.sub (continuous_id.continuousOn.mul cv)).mono Icc_subset_Ici_self
    · intro y hy
      have d := (db y hy.1).sub ((hasDerivAt_id y).mul (dv y hy.1))
      convert d using 1
      dsimp [g]
      rw [min_eq_right hy.2.le]
      ring
    · exact small
  change (∫ y in Ioi 0, g y) = b x
  rw [← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp small) large,
    ← intervalIntegral.integral_of_le hx.le, left, tail, b0]
  ring
end BrownianSearch

#print axioms BrownianSearch.green_of_poisson
