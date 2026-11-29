import BrownianSearch
import GaussianClock

open MeasureTheory Real Set Filter
open scoped ENNReal Topology
namespace BrownianSearch
noncomputable section

/-- Information about one Brownian excursion used by the uniqueness theorem.
The normalization is the limit of the hit probability at a vanishing distance. -/
structure HitProfile (μ : Measure Time) (D : ℝ) where
  f : Distance → ℝ
  cont : Continuous f
  pos : ∀ x, 0 < f x
  tail : ∀ x : Distance, ENNReal.ofReal (f x) = folded D μ (Ioi x.val)
  atOrigin : Tendsto (fun n : ℕ => f ⟨1/(n+1:ℝ), by change (0:ℝ) < 1 / (n+1); positivity⟩) atTop (𝓝 1)

/-- Two clocks attaining the same finite Green bound for the same nonzero
target density must have the same probability law. -/
theorem optimal_clock_unique (m : Measure Distance) [SFinite m] [NeZero m]
    [m.IsOpenPosMeasure] {D : ℝ} (hD : 0 < D) (p : Distance → ℝ)
    (mp : Measurable p) (nonzero : ∃ᶠ x in ae m, 0 < p x)
    (μ ν : Measure Time) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : HitProfile μ D) (B : HitProfile ν D) :
    let P := halfLine D hD p A.f mp A.cont.measurable A.pos
    let Q := halfLine D hD p B.f mp B.cont.measurable B.pos
    Model.total m P.base ≠ ⊤ →
    Model.total m P.cost = Model.total m P.base →
    Model.total m Q.cost = Model.total m Q.base → μ = ν := by
  intro P Q finite hP hQ
  obtain ⟨c,hc⟩ := (P.equality_iff m finite).mp hP
  obtain ⟨d,hd⟩ := (Q.equality_iff m finite).mp hQ
  change ∀ᵐ x ∂m, sqrt (p x) = c * A.f x at hc
  change ∀ᵐ x ∂m, sqrt (p x) = d * B.f x at hd
  have ce : (fun x => c*A.f x) = (fun x => d*B.f x) :=
    ((continuous_const.mul A.cont).ae_eq_iff_eq m (continuous_const.mul B.cont)).mp
      (by filter_upwards [hc, hd] with x hx hy using hx.symm.trans hy)
  have cd : c = d := by
    let x (n : ℕ) : Distance := ⟨1/(n+1:ℝ), by change (0:ℝ) < 1 / (n+1); positivity⟩
    have hA : Tendsto (fun n => c*A.f (x n)) atTop (𝓝 c) := by
      simpa [x] using A.atOrigin.const_mul c
    have hB : Tendsto (fun n => d*B.f (x n)) atTop (𝓝 d) := by
      simpa [x] using B.atOrigin.const_mul d
    exact tendsto_nhds_unique (hA.congr fun n => congrFun ce (x n)) hB
  have nz : c ≠ 0 := by
    intro hz
    obtain ⟨x,hp,hf⟩ := (nonzero.and_eventually hc).exists
    have hpos := sqrt_pos.mpr hp
    simp [hz] at hf
    exact hpos.ne' hf
  apply clock_of_hit_tails hD μ ν
  intro x hx
  let y : Distance := ⟨x,hx⟩
  rw [← A.tail y, ← B.tail y]
  apply congrArg ENNReal.ofReal
  apply mul_left_cancel₀ nz
  simpa only [← cd] using congrFun ce y

end
end BrownianSearch
#print axioms BrownianSearch.optimal_clock_unique
