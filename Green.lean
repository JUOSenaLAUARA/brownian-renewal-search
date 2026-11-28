import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter
open scoped ENNReal
namespace BrownianSearch
noncomputable section

variable {X : Type*} [MeasurableSpace X]
/-- A measurable, strictly positive symmetric Green kernel; h is the square
root of the target density and f is the one-excursion hit probability. -/
structure Model (X : Type*) [MeasurableSpace X] where
  K : X × X → ℝ
  h : X → ℝ
  f : X → ℝ
  mK : Measurable K
  mh : Measurable h
  mf : Measurable f
  posK : ∀ z, 0 < K z
  nonnegH : ∀ x, 0 ≤ h x
  posF : ∀ x, 0 < f x
  symm : ∀ x y, K (x,y) = K (y,x)

namespace Model
variable (M : Model X)

def cost (z : X × X) := M.K z * M.h z.1 ^ 2 * M.f z.2 / M.f z.1
def base (z : X × X) := M.K z * M.h z.1 * M.h z.2
def gap (z : X × X) := M.K z * (M.h z.1 * M.f z.2 - M.h z.2 * M.f z.1)^2 /
    (2 * M.f z.1 * M.f z.2)

private theorem paired (z : X × X) :
    (M.cost z + M.cost z.swap)/2 = M.base z + M.gap z := by
  rcases z with ⟨x,y⟩
  simp only [cost, base, gap, Prod.swap_prod_mk, ← M.symm x y]
  field_simp [(M.posF x).ne', (M.posF y).ne']
  ring

variable (μ : Measure X) [SFinite μ]
def total (g : X × X → ℝ) := ∫⁻ z, ENNReal.ofReal (g z) ∂μ.prod μ
private theorem positive_cost (z : X × X) : 0 ≤ M.cost z := by
  unfold cost
  have := M.posK z
  have := M.posF z.1
  have := M.posF z.2
  positivity

theorem remainder : total μ M.cost = total μ M.base + total μ M.gap := by
  have swap : total μ (fun z => M.cost z.swap) = total μ M.cost :=
    lintegral_prod_swap (fun z => ENNReal.ofReal (M.cost z))
  have add (a b : X × X → ℝ) (ma : Measurable a) (ha : ∀ z, 0 ≤ a z)
      (hb : ∀ z, 0 ≤ b z) :
      total μ (fun z => a z + b z) = total μ a + total μ b := by
    unfold total
    simp only [ENNReal.ofReal_add (ha _) (hb _)]
    exact lintegral_add_left ma.ennreal_ofReal _
  have mc : Measurable M.cost := by unfold cost; have := M.mK; have := M.mh; have := M.mf; fun_prop
  have mb : Measurable M.base := by unfold base; have := M.mK; have := M.mh; fun_prop
  have hb (z) : 0 ≤ M.base z := by
    exact mul_nonneg (mul_nonneg (M.posK z).le (M.nonnegH _)) (M.nonnegH _)
  have hg (z) : 0 ≤ M.gap z := by
    unfold gap
    have := M.posK z
    have := M.posF z.1
    have := M.posF z.2
    positivity
  have eqsum : (fun z => M.cost z + M.cost z.swap) =
      (fun z => (M.base z + M.gap z) + (M.base z + M.gap z)) := by
    funext z
    linarith [M.paired z]
  have mg : Measurable M.gap := by unfold gap; have := M.mK; have := M.mh; have := M.mf; fun_prop
  have e := congrArg (total μ) eqsum
  rw [add _ _ mc M.positive_cost (fun z => M.positive_cost z.swap), swap,
    add _ _ (mb.add mg) (fun z => add_nonneg (hb z) (hg z)) (fun z => add_nonneg (hb z) (hg z)),
    add _ _ mb hb hg] at e
  simpa only [← two_mul, ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)] using e

theorem lower_bound : total μ M.base ≤ total μ M.cost := by
  rw [M.remainder μ]
  exact le_self_add

theorem equality_iff [NeZero μ] (finite : total μ M.base ≠ ⊤) :
    total μ M.cost = total μ M.base ↔ ∃ c : ℝ, ∀ᵐ x ∂μ, M.h x = c*M.f x := by
  have mg : Measurable M.gap := by unfold gap; have := M.mK; have := M.mh; have := M.mf; fun_prop
  have zero_iff (z : X × X) : ENNReal.ofReal (M.gap z) = 0 ↔
      M.h z.1 * M.f z.2 = M.h z.2 * M.f z.1 := by
    have h1 := M.posF z.1
    have h2 := M.posF z.2
    have hk := M.posK z
    rw [ENNReal.ofReal_eq_zero, gap]
    constructor
    · intro h
      by_contra hne
      have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      exact (not_lt_of_ge h) (by positivity)
    · intro h
      simp [h]
  rw [M.remainder μ, add_comm]
  constructor
  · intro e
    have hg := (lintegral_eq_zero_iff mg.ennreal_ofReal).mp
      (show total μ M.gap = 0 by exact (ENNReal.add_left_inj finite).mp (by simpa using e))
    obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod hg).exists
    refine ⟨M.h x / M.f x, ?_⟩
    filter_upwards [hx] with y hy
    have he := (zero_iff (x,y)).mp hy
    field_simp [(M.posF x).ne']
    linarith
  · rintro ⟨c,hc⟩
    have hz : total μ M.gap = 0 := by
      apply (lintegral_eq_zero_iff mg.ennreal_ofReal).mpr
      have hx' := Measure.quasiMeasurePreserving_fst (ν := μ) |>.ae_eq_comp
        (show M.h =ᵐ[μ] (fun x => c*M.f x) from hc)
      have hy' := Measure.quasiMeasurePreserving_snd (μ := μ) |>.ae_eq_comp
        (show M.h =ᵐ[μ] (fun x => c*M.f x) from hc)
      filter_upwards [hx', hy'] with z hx hy
      change M.h z.1 = c * M.f z.1 at hx
      change M.h z.2 = c * M.f z.2 at hy
      apply (zero_iff z).mpr
      rw [hx, hy]
      ring
    simp [hz]

/-- A pointwise proportional profile attains the bound, including infinite values. -/
theorem attain (c : ℝ) (hc : ∀ x, M.h x = c * M.f x) :
    total μ M.cost = total μ M.base := by
  rw [M.remainder μ]
  have hz : M.gap = fun _ => 0 := by
    funext z
    simp only [gap, hc]
    ring
  simp [hz, total]

end Model
end
end BrownianSearch
