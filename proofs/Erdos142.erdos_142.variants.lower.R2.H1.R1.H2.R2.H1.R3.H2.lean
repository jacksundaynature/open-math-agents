import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3
import Mathlib

namespace OMA.S7aux

open OMA.R_Erdos142_erdos_142_variants_lower_R2

theorem r_le (k N : ℕ) : Set.IsAPOfLengthFree.maxCard k N ≤ N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, _, rfl⟩
  exact (Finset.card_mono hS).trans_eq (by simp)

theorem r3_pos (n : ℕ) (hn : 0 < n) : 1 ≤ Set.IsAPOfLengthFree.maxCard 3 n := by
  have h := card_le_maxCard (k := 3) (N := n) (S := {1}) (by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    omega) (by
    intro t ht hap
    obtain ⟨a, d, hc, -⟩ := hap
    rw [ENat.card_coe_set_eq] at hc
    have h := Set.encard_le_encard ht
    rw [hc] at h
    simp at h)
  simpa using h

theorem r_mul (k n : ℕ) : ∀ q : ℕ,
    Set.IsAPOfLengthFree.maxCard k (q * n) ≤ q * Set.IsAPOfLengthFree.maxCard k n := by
  intro q
  induction q with
  | zero => simpa using r_le k 0
  | succ q ih =>
    have h := maxCard_add_le k (q * n) n
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

end OMA.S7aux

open OMA.S7aux OMA.R_Erdos142_erdos_142_variants_lower_R2 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H2 := by
  intro k N hN
  show ∃ m n : ℕ, 0 < n ∧ n ≤ N ∧
    2 ^ m * Set.IsAPOfLengthFree.maxCard 3 n = n ∧
    (∀ j, 0 < j → j < n → j < 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 j) ∧
    N < 2 ^ (m + 1) * Set.IsAPOfLengthFree.maxCard 3 N ∧
    n * Set.IsAPOfLengthFree.maxCard k N ≤ 2 * N * Set.IsAPOfLengthFree.maxCard k n
  classical
  have hP0 : 2 ^ 0 * Set.IsAPOfLengthFree.maxCard 3 N ≤ N := by simpa using r_le 3 N
  have hRN := r3_pos N hN
  obtain ⟨m, hPm, hm1⟩ : ∃ m, 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 N ≤ N ∧
      N < 2 ^ (m + 1) * Set.IsAPOfLengthFree.maxCard 3 N := by
    refine ⟨Nat.findGreatest (fun m => 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 N ≤ N) N,
      Nat.findGreatest_spec (P := fun m => 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 N ≤ N)
        (Nat.zero_le N) hP0, ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hlt : Nat.findGreatest (fun m => 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 N ≤ N) N + 1
        < 2 ^ (Nat.findGreatest (fun m => 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 N ≤ N) N + 1) :=
      Nat.lt_two_pow_self
    have hle : 2 ^ (Nat.findGreatest (fun m => 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 N ≤ N) N + 1)
        ≤ N := le_trans (Nat.le_mul_of_pos_right _ hRN) hcon
    have hgN : Nat.findGreatest (fun m => 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 N ≤ N) N + 1
        ≤ N := le_trans hlt.le hle
    have := Nat.le_findGreatest
      (P := fun m => 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 N ≤ N) hgN hcon
    omega
  have hex : ∃ n, 0 < n ∧ 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 n ≤ n := ⟨N, hN, hPm⟩
  have hspec := Nat.find_spec hex
  have hnN : Nat.find hex ≤ N := Nat.find_min' hex ⟨hN, hPm⟩
  have hprev : ∀ j, 0 < j → j < Nat.find hex →
      j < 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 j := by
    intro j hj hjn
    by_contra hcon
    exact Nat.find_min hex hjn ⟨hj, by omega⟩
  refine ⟨m, Nat.find hex, hspec.1, hnN, ?_, hprev, hm1, ?_⟩
  · apply le_antisymm hspec.2
    rcases Nat.lt_or_ge 1 (Nat.find hex) with h1 | h1
    · have h2 := hprev (Nat.find hex - 1) (by omega) (by omega)
      have h3 : Set.IsAPOfLengthFree.maxCard 3 (Nat.find hex - 1) ≤
          Set.IsAPOfLengthFree.maxCard 3 (Nat.find hex) := maxCard_monotone 3 (by omega)
      have h4 := Nat.mul_le_mul_left (2 ^ m) h3
      omega
    · have h2 := r3_pos _ hspec.1
      have h3 : 0 < 2 ^ m := by positivity
      have h4 : 1 ≤ 2 ^ m * Set.IsAPOfLengthFree.maxCard 3 (Nat.find hex) := Nat.mul_pos h3 h2
      omega
  · have hn := hspec.1
    have h1 := Nat.div_add_mod (N + Nat.find hex - 1) (Nat.find hex)
    have h2 := Nat.mod_lt (N + Nat.find hex - 1) hn
    have h3 : Set.IsAPOfLengthFree.maxCard k N ≤
        Set.IsAPOfLengthFree.maxCard k ((N + Nat.find hex - 1) / Nat.find hex * Nat.find hex) :=
      maxCard_monotone k (by rw [Nat.mul_comm]; omega)
    have h4 := r_mul k (Nat.find hex) ((N + Nat.find hex - 1) / Nat.find hex)
    have h5 : Nat.find hex * ((N + Nat.find hex - 1) / Nat.find hex) ≤ 2 * N := by omega
    calc Nat.find hex * Set.IsAPOfLengthFree.maxCard k N
        ≤ Nat.find hex * ((N + Nat.find hex - 1) / Nat.find hex *
            Set.IsAPOfLengthFree.maxCard k (Nat.find hex)) :=
          Nat.mul_le_mul_left _ (h3.trans h4)
      _ = Nat.find hex * ((N + Nat.find hex - 1) / Nat.find hex) *
            Set.IsAPOfLengthFree.maxCard k (Nat.find hex) := by ring
      _ ≤ 2 * N * Set.IsAPOfLengthFree.maxCard k (Nat.find hex) := Nat.mul_le_mul_right _ h5
