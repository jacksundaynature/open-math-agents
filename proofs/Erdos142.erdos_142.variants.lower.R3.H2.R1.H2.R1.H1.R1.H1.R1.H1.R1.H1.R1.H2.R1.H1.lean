import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
open Real Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k N _ μ χ ε hε h
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hexp : ∀ z : ZMod N × ZMod N, (∏ j : Fin k, ((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ)) - 1
      = ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
          ∏ j ∈ U, (((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ) - 1) := by
    intro z
    have e : ∏ j : Fin k, ((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ)
        = ∏ j : Fin k, (1 + (((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ) - 1)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      ring
    rw [e, Finset.prod_one_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    simp
  have hE : (𝔼 z : ZMod N × ZMod N, χ z * ((∏ j : Fin k, ((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ)) - 1))
      = ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
          𝔼 z : ZMod N × ZMod N, χ z * ∏ j ∈ U, (((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ) - 1) := by
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
  rw [hE] at h
  have hb := (norm_sum_le ((Finset.univ : Finset (Fin k)).powerset.erase ∅)
    (fun U => 𝔼 z : ZMod N × ZMod N, χ z * ∏ j ∈ U, (((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ) - 1))).trans
    (Finset.sum_le_sum fun U hU => hcon U (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hU)))
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub Nat.one_le_two_pow] at hb
  have h2 : (0:ℝ) < 2^k := by positivity
  have h3 : ((2^k : ℕ) : ℝ) = 2^k := by norm_num
  rw [h3] at hb
  have h4 : ((2:ℝ)^k - ((1:ℕ):ℝ)) * (ε / 2^k) < ε := by
    rw [Nat.cast_one, sub_mul, mul_div_cancel₀ _ h2.ne']
    linarith [div_pos hε h2]
  linarith
