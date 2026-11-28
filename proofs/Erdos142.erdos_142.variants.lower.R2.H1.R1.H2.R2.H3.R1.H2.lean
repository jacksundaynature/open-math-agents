import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1.H2 := by
  intro c η hc hη
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Summable (fun m : ℕ => (Real.log 2)⁻¹ ^ 2 * ((m : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp ((2 / c) ^ (1 / η)) / Real.log 2)
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop 1] with m hm hm1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hx : Real.exp ((2 / c) ^ (1 / η)) < m * Real.log 2 := by
    have : Real.exp ((2 / c) ^ (1 / η)) / Real.log 2 < m :=
      lt_of_lt_of_le hM (by exact_mod_cast hm)
    rwa [div_lt_iff₀ hl2] at this
  have hlog : Real.log ((2 : ℝ) ^ m) = m * Real.log 2 := Real.log_pow _ _
  rw [hlog]
  have hxpos : 0 < (m : ℝ) * Real.log 2 := by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (m * Real.log 2) := ⟨_, rfl⟩
  rw [← hL]
  have hL1 : (2 / c) ^ (1 / η) < L := by
    rw [hL, Real.lt_log_iff_exp_lt hxpos]
    exact hx
  have h0 : (0 : ℝ) ≤ (2 / c) ^ (1 / η) := Real.rpow_nonneg (by positivity) _
  have hL0 : 0 < L := lt_of_le_of_lt h0 hL1
  have hLη : 2 / c ≤ L ^ η := by
    have := Real.rpow_le_rpow h0 hL1.le hη.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one] at this
  have h1 : L ^ (1 + η) = L * L ^ η := by rw [Real.rpow_add hL0, Real.rpow_one]
  have h2 : 2 * L ≤ c * L ^ (1 + η) := by
    rw [h1]
    have : 2 ≤ c * L ^ η := by rwa [div_le_iff₀' hc] at hLη
    nlinarith
  calc Real.exp (-c * L ^ (1 + η)) ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.log 2)⁻¹ ^ 2 * ((m : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_neg, show 2 * L = L + L by ring, Real.exp_add, hL, Real.exp_log hxpos]
      field_simp
