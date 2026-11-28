import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Real Set
namespace BrownianSearch
noncomputable section

/-- Laplace transform of the gamma mixing density at distance x. -/
theorem gamma_profile {a α x : ℝ} (ha : 0 < a) (hα : 0 < α) (hx : 0 ≤ x) :
    (∫ k in Ioi (0:ℝ), (a ^ α / Gamma α * (k ^ (α-1) * exp (-(a*k)))) * exp (-(x*k))) =
    (a/(a+x)) ^ α := by
  have hap : 0 < a+x := by linarith
  have e (k : ℝ) : (a ^ α / Gamma α * (k ^ (α-1) * exp (-(a*k)))) * exp (-(x*k)) =
      a ^ α / Gamma α * (k ^ (α-1) * exp (-((a+x)*k))) := by
    rw [show -((a+x)*k) = -(a*k) + -(x*k) by ring, exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hα hap, one_div,
    inv_rpow hap.le, div_rpow ha.le hap.le]
  field_simp [(Gamma_pos_of_pos hα).ne', (rpow_pos_of_pos hap α).ne']

/-- In dimensionless distance u=1+x/a, the inner tail is an elementary power. -/
theorem lomax_tail {α u : ℝ} (hα : 1 < α) (hu : 0 < u) :
    (∫ t in Ioi u, t ^ (-α)) = u ^ (1-α) / (α-1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hu, show -α+1 = 1-α by ring]
  rw [show 1-α = -(α-1) by ring, div_neg, neg_div, neg_neg]

theorem lomax_integrability {α : ℝ} :
    (IntegrableOn (fun x : ℝ => x ^ (-α)) (Ioi 1) ∧
     IntegrableOn (fun x : ℝ => x ^ (2*(1-α))) (Ioi 1)) ↔ 3/2 < α := by
  rw [integrableOn_Ioi_rpow_iff zero_lt_one, integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor
  · rintro ⟨_,h⟩
    linarith
  · intro h
    constructor <;> linarith

/-- Evaluate the square-tail bound after u=1+x/a, including its physical prefactor. -/
theorem lomax_minimum_value {D a α : ℝ} (hα : 3/2 < α) :
    a^2*(2*α-1)/D * (∫ u in Ioi (1:ℝ), (∫ t in Ioi u, t ^ (-α))^2) =
    a^2*(2*α-1)/(D*(α-1)^2*(2*α-3)) := by
  have h1 : 1 < α := by linarith
  have h2 : 2*(1-α) < -1 := by linarith
  have e : (∫ u in Ioi (1:ℝ), (∫ t in Ioi u, t ^ (-α))^2) =
      ∫ u in Ioi (1:ℝ), u ^ (2*(1-α)) / (α-1)^2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hp : 0 < u := lt_trans zero_lt_one hu
    dsimp only
    rw [lomax_tail h1 hp, div_pow, mul_comm (2:ℝ), Real.rpow_mul hp.le, Real.rpow_two]
  rw [e, integral_div, integral_Ioi_rpow_of_lt h2 zero_lt_one, Real.one_rpow]
  have he : 2*(1-α)+1 = -(2*α-3) := by ring
  rw [he]
  simp only [div_neg, neg_div, neg_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end BrownianSearch
