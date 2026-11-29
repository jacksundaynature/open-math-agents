import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.H2 := by
  refine ⟨3, 1, 1, le_rfl, le_rfl, one_pos, ?_⟩
  intro N S hN hS hfree hpos hsq hexp
  exfalso
  have hs1 : (1:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast hpos
  have hsq' : (S.card:ℝ)^2 < (N:ℝ) := by exact_mod_cast hsq
  have hn : (16:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hx : 0 < 4 * (N:ℝ) / (S.card:ℝ) := by positivity
  have e : Real.exp (3 * Real.log (4 * (N:ℝ) / (S.card:ℝ)) ^ (1:ℝ)) = (4 * (N:ℝ) / (S.card:ℝ))^3 := by
    rw [Real.rpow_one, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hx]
  rw [e, div_pow, div_le_iff₀ (by positivity)] at hexp
  have h1 : (S.card:ℝ)^3 ≤ (N:ℝ)^2 := by nlinarith
  have h2 : (N:ℝ) * (S.card:ℝ)^3 ≤ (N:ℝ)^3 := by nlinarith
  nlinarith [pow_pos (show (0:ℝ) < N by linarith) 3]
