import Lomax
open MeasureTheory Real Set
open scoped ENNReal
namespace BrownianSearch
noncomputable section

/-- Dimensionless square-tail bound. Nonintegrability is represented by infinity. -/
def lomaxBound (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (1:ℝ), (∫⁻ t in Ioi u, ENNReal.ofReal (t ^ (-α)))^2

theorem lomaxBound_reduce {α : ℝ} (hα : 1 < α) :
    lomaxBound α = ENNReal.ofReal ((α-1)⁻¹ ^ 2) *
      ∫⁻ u in Ioi (1:ℝ), ENNReal.ofReal (u ^ (2*(1-α))) := by
  rw [lomaxBound, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi (ae_of_all _ ?_)
  intro u hu
  have hp : 0 < u := lt_trans zero_lt_one hu
  have hn : 0 ≤ᵐ[volume.restrict (Ioi u)] (fun t : ℝ => t ^ (-α)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hp.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) hp) hn,
    lomax_tail hα hp, ← ENNReal.ofReal_pow (div_nonneg (Real.rpow_nonneg hp.le _) (by linarith)) 2,
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm (2:ℝ), Real.rpow_mul hp.le, Real.rpow_two]
  congr 1
  ring

theorem lomaxBound_infinite {α : ℝ} (hα : α ≤ 3/2) : lomaxBound α = ⊤ := by
  have hcrit : lomaxBound (3/2) = ⊤ := by
    rw [lomaxBound_reduce (by norm_num : (1:ℝ)<3/2)]
    norm_num
    have hn : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun t : ℝ => t ^ (-(1:ℝ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (le_trans zero_le_one ht.le) _
    have hdiv : (∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (t ^ (-(1:ℝ)))) = ⊤ := by
      by_contra hh
      have hi := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hn).mp hh
      exact (lt_irrefl (-1:ℝ)) ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hi)
    rw [hdiv]
    norm_num
  apply top_unique
  rw [← hcrit]
  apply setLIntegral_mono' measurableSet_Ioi
  intro u hu
  apply pow_le_pow_left' _ 2
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
    (le_trans (le_of_lt hu) (le_of_lt ht)) (by linarith))

theorem lomaxBound_finite_value {α : ℝ} (hα : 3/2 < α) :
    lomaxBound α = ENNReal.ofReal (1/((α-1)^2*(2*α-3))) := by
  rw [lomaxBound_reduce (by linarith)]
  have hp : 2*(1-α) < -1 := by linarith
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun t : ℝ => t ^ (2*(1-α))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (le_trans zero_le_one ht.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp zero_lt_one) hn,
    integral_Ioi_rpow_of_lt hp zero_lt_one, Real.one_rpow, ← ENNReal.ofReal_mul (sq_nonneg _),
    show 2*(1-α)+1 = -(2*α-3) by ring]
  congr 1
  simp only [div_eq_mul_inv, inv_neg, mul_inv_rev, inv_pow]
  ring

end
end BrownianSearch
#print axioms BrownianSearch.lomaxBound_infinite
#print axioms BrownianSearch.lomaxBound_finite_value
