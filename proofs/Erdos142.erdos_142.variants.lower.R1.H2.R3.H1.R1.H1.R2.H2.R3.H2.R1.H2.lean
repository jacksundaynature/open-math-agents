import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1.H2 := by
  intro j
  induction j with
  | zero =>
    intro N hN A hA hd
    refine ⟨0, N, 0, A, le_rfl, hN, hA, by simp, hd, by simp; omega, ?_⟩
    intro t M hM
    have : (A ∩ Finset.Icc t (t + M)).card ≤ M + 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp; omega)
    simp at hM ⊢
    omega
  | succ j ih =>
    intro N hN A hA hd
    by_cases hu : ∀ t M : ℕ, N ≤ 2 * 2 ^ (j + 1) * M →
        2 ^ (j + 1) * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M
    · exact ⟨j + 1, N, 0, A, le_rfl, hN, hA, by simp, hd,
        Nat.le_mul_of_pos_left _ (by positivity), hu⟩
    · simp only [not_forall, not_le] at hu
      obtain ⟨t, M, hM, hbig⟩ := hu
      classical
      have hcard : (A ∩ Finset.Icc t (t + M)).card ≤
          ((Finset.range (M + 1)).filter (fun b => t + b ∈ A)).card := by
        refine Finset.card_le_card_of_injOn (fun x => x - t) ?_ ?_
        · intro x hx
          simp only [Finset.coe_inter, Finset.coe_Icc, Set.mem_inter_iff, Finset.mem_coe,
            Set.mem_Icc] at hx
          show x - t ∈ _
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
          rw [show t + (x - t) = x by omega]
          exact hx.1
        · intro x hx y hy h
          simp only [Finset.coe_inter, Finset.coe_Icc, Set.mem_inter_iff, Finset.mem_coe,
            Set.mem_Icc] at hx hy
          simp only at h
          omega
      have hd' : M + 1 ≤ 2 ^ j * ((Finset.range (M + 1)).filter (fun b => t + b ∈ A)).card := by
        have h1 : 2 * M < 2 ^ (j + 1) * ((Finset.range (M + 1)).filter (fun b => t + b ∈ A)).card :=
          lt_of_lt_of_le hbig (Nat.mul_le_mul_left _ hcard)
        rw [pow_succ] at h1
        nlinarith
      obtain ⟨i, n, u, B, hi, hn, hB, hBA, hdens, hlen, hunif⟩ :=
        ih (M + 1) (by omega) _ (Finset.filter_subset _ _) hd'
      refine ⟨i, n, t + u, B, by omega, hn, hB, ?_, hdens, ?_, hunif⟩
      · intro b hb
        have := (Finset.mem_filter.mp (hBA b hb)).2
        rw [add_assoc]
        exact this
      · calc N ≤ 2 * 2 ^ (j + 1) * (M + 1) := hM.trans (Nat.mul_le_mul_left _ (by omega))
          _ ≤ 2 * 2 ^ (j + 1) * (2 ^ ((j + 1) ^ 2) * n) := Nat.mul_le_mul_left _ hlen
          _ = 2 ^ (1 + (j + 1) + (j + 1) ^ 2) * n := by ring
          _ ≤ 2 ^ ((j + 1 + 1) ^ 2) * n :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
