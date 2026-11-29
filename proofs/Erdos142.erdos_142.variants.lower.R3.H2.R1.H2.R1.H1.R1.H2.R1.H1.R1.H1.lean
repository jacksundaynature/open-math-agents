import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.S18t
open Set

theorem tri (d : ℕ) (P : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (h01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) :
    (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) - P i (fun j => z (j.castLE i.isLt.le))))
      ∈ Icc (0 : ℝ) 1 := by
  have uniq : ∀ z z' : Fin d → ℤ,
      φ (fun i => (z i : ℝ) - P i (fun j => z (j.castLE i.isLt.le))) ≠ 0 →
      φ (fun i => (z' i : ℝ) - P i (fun j => z' (j.castLE i.isLt.le))) ≠ 0 → z = z' := by
    intro z z' hz hz'
    have key : ∀ n : ℕ, ∀ i : Fin d, i.val = n → z i = z' i := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi
        have hfun : (fun j : Fin i.val => z (j.castLE i.isLt.le))
            = (fun j : Fin i.val => z' (j.castLE i.isLt.le)) := by
          funext j
          exact ih j.val (by rw [← hi]; exact j.isLt) (j.castLE i.isLt.le) rfl
        have h1 : |(z i : ℝ) - P i (fun j : Fin i.val => z (j.castLE i.isLt.le))| ≤ 1 / 4 :=
          hs _ hz i
        have h2 : |(z' i : ℝ) - P i (fun j : Fin i.val => z' (j.castLE i.isLt.le))| ≤ 1 / 4 :=
          hs _ hz' i
        rw [hfun] at h1
        rw [abs_le] at h1 h2
        have h3 : |((z i - z' i : ℤ) : ℝ)| < 1 := by
          rw [abs_lt]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have h4 : |z i - z' i| < 1 := by exact_mod_cast h3
        have h5 := Int.abs_lt_one_iff.mp h4
        omega
    funext i
    exact key i.val i rfl
  by_cases hex : ∃ z0 : Fin d → ℤ,
      φ (fun i => (z0 i : ℝ) - P i (fun j => z0 (j.castLE i.isLt.le))) ≠ 0
  · obtain ⟨z0, hz0⟩ := hex
    rw [tsum_eq_single z0 (fun z hz => by
      by_contra hne
      exact hz (uniq z z0 hne hz0))]
    exact h01 _
  · have hz : ∀ z0 : Fin d → ℤ,
        φ (fun i => (z0 i : ℝ) - P i (fun j => z0 (j.castLE i.isLt.le))) = 0 :=
      fun z0 => not_not.mp fun h => hex ⟨z0, h⟩
    simp [hz]

end OMA.S18t

namespace OMA.S18b
open Finset Real
open scoped BigOperators

theorem block_sum (f : ℕ → ℝ) (P : ℕ) : ∀ K : ℕ,
    ∑ i ∈ range (K * P), f i = ∑ m ∈ range K, ∑ i ∈ range P, f (m * P + i) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem expect_fin (g : ℕ → ℝ) (n : ℕ) :
    (𝔼 i : Fin n, g i.val) = (∑ i ∈ range n, g i) / n := by
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_eq_sum_range (fun i => g i) n]
  simp

theorem prime_block (x a : ℝ) (N : ℕ) (f : ℕ → ℝ) (hx : 2 ≤ x) (ha : 0 ≤ a)
    (hN : exp ((2 + x) ^ 2) ≤ N) (hf : ∀ i < N, f i ≤ 1)
    (hmean : a + exp (-x) ≤ 𝔼 i : Fin N, f i.val) :
    ∃ P m : ℕ, Nat.Prime P ∧ exp x ≤ P ∧ (m + 1) * P ≤ N ∧
      exp (-((2 + x) ^ 2)) * N ≤ exp (-x) * P ∧ a ≤ 𝔼 i : Fin P, f (m * P + i.val) := by
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (exp_pos _) hN
  have hNpos' : 0 < N := by exact_mod_cast hNpos
  set c : ℝ := exp ((2 + x) ^ 2 - 2 * x) with hc
  have hc4 : 4 ≤ c := by
    have h1 := Real.add_one_le_exp ((2 + x) ^ 2 - 2 * x)
    nlinarith
  set Y : ℝ := max (exp x) (N * exp (x - (2 + x) ^ 2)) with hY
  have hY1 : exp x ≤ Y := le_max_left _ _
  have hY2 : N * exp (x - (2 + x) ^ 2) ≤ Y := le_max_right _ _
  have hex1 : (1 : ℝ) ≤ exp x := Real.one_le_exp (by linarith)
  have hYpos : 0 < Y := lt_of_lt_of_le (exp_pos _) hY1
  have e1 : exp (-x) * exp ((2 + x) ^ 2) = exp x * c := by
    rw [hc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : exp (-x) = exp (x - (2 + x) ^ 2) * c := by
    rw [hc, ← Real.exp_add]; congr 1; ring
  have e3 : exp (-x) * exp (x - (2 + x) ^ 2) = exp (-((2 + x) ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : 4 * Y ≤ exp (-x) * N := by
    rw [hY]
    rcases max_cases (exp x) (N * exp (x - (2 + x) ^ 2)) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      calc 4 * exp x ≤ exp x * c := by nlinarith [exp_pos x]
        _ = exp (-x) * exp ((2 + x) ^ 2) := e1.symm
        _ ≤ exp (-x) * N := by gcongr
    · rw [h, e2]
      have := exp_pos (x - (2 + x) ^ 2)
      nlinarith [mul_pos hNpos this]
  have hn0 : ⌈Y⌉₊ ≠ 0 := by
    have : 0 < ⌈Y⌉₊ := Nat.ceil_pos.mpr hYpos
    omega
  obtain ⟨Q, hQp, hQ1, hQ2⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈Y⌉₊ hn0
  have hYQ : Y < Q := lt_of_le_of_lt (Nat.le_ceil Y) (by exact_mod_cast hQ1)
  have hQ4 : (Q : ℝ) ≤ 4 * Y := by
    have h1 : (Q : ℝ) ≤ 2 * (⌈Y⌉₊ : ℝ) := by exact_mod_cast hQ2
    have h2 : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hYpos.le
    linarith
  have hQpos : (0 : ℝ) < Q := lt_trans hYpos hYQ
  have hQpos' : 0 < Q := hQp.pos
  have hem1 : exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hQN : (Q : ℝ) ≤ exp (-x) * N := le_trans hQ4 hE
  have hQN' : Q ≤ N := by
    have : (Q : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  set K : ℕ := N / Q with hK
  have hK1 : 1 ≤ K := (Nat.one_le_div_iff hQpos').mpr hQN'
  have hKQ : K * Q ≤ N := Nat.div_mul_le_self N Q
  have hrem : N - K * Q < Q := by
    have := Nat.mod_lt N hQpos'
    have h2 := Nat.div_add_mod N Q
    have h3 : K * Q = Q * (N / Q) := by rw [hK, Nat.mul_comm]
    omega
  rw [expect_fin f N] at hmean
  have hsum : (a + exp (-x)) * N ≤ ∑ i ∈ range N, f i := by
    rwa [le_div_iff₀ hNpos] at hmean
  by_cases hex : ∃ m < K, a * Q ≤ ∑ i ∈ range Q, f (m * Q + i)
  · obtain ⟨m, hm, hblock⟩ := hex
    refine ⟨Q, m, hQp, le_trans hY1 hYQ.le, ?_, ?_, ?_⟩
    · calc (m + 1) * Q ≤ K * Q := Nat.mul_le_mul_right _ hm
        _ ≤ N := hKQ
    · calc exp (-((2 + x) ^ 2)) * N = exp (-x) * (N * exp (x - (2 + x) ^ 2)) := by
            rw [← e3]; ring
        _ ≤ exp (-x) * Q := by
            have := exp_pos (-x)
            have h5 : N * exp (x - (2 + x) ^ 2) ≤ (Q : ℝ) := le_trans hY2 hYQ.le
            gcongr
    · rw [expect_fin (fun i => f (m * Q + i)) Q, le_div_iff₀ hQpos]
      exact hblock
  · exfalso
    push_neg at hex
    have hsplit : ∑ i ∈ range N, f i
        = ∑ i ∈ range (K * Q), f i + ∑ i ∈ range (N - K * Q), f (K * Q + i) := by
      rw [← Finset.sum_range_add, Nat.add_sub_cancel' hKQ]
    have h1 : ∑ i ∈ range (K * Q), f i < K * (a * Q) := by
      rw [block_sum]
      calc ∑ m ∈ range K, ∑ i ∈ range Q, f (m * Q + i) < ∑ m ∈ range K, a * Q :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
              (fun m hm => hex m (Finset.mem_range.mp hm))
        _ = K * (a * Q) := by simp
    have h2 : ∑ i ∈ range (N - K * Q), f (K * Q + i) ≤ Q := by
      calc ∑ i ∈ range (N - K * Q), f (K * Q + i) ≤ ∑ i ∈ range (N - K * Q), (1 : ℝ) :=
            Finset.sum_le_sum fun i hi => hf _ (by have := Finset.mem_range.mp hi; omega)
        _ = ((N - K * Q : ℕ) : ℝ) := by simp
        _ ≤ Q := by exact_mod_cast hrem.le
    have h3 : (K : ℝ) * Q ≤ N := by exact_mod_cast hKQ
    have h4 : (K : ℝ) * (a * Q) ≤ a * N := by nlinarith
    linarith

end OMA.S18b


open Real MvPolynomial Set in
open scoped NNReal BigOperators in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro k hk patch ok result τ hτ hτ2 E hE x a b D hx ha hab hb rule N f hN hok hmean
  obtain ⟨hf01, hfree⟩ := hok
  have h1x : (1 : ℝ) ≤ 2 + x := by linarith
  have hX2 : (2 + x) ^ 2 ≤ (2 + x) ^ E := pow_le_pow_right₀ h1x hE
  have hXx : x ≤ (2 + x) ^ E := by
    have : (2 + x) ^ 1 ≤ (2 + x) ^ E := pow_le_pow_right₀ h1x (by omega)
    rw [pow_one] at this
    linarith
  have ha0 : 0 < a := lt_of_lt_of_le (exp_pos _) ha
  have hN2 : exp ((2 + x) ^ 2) ≤ N := (exp_le_exp.mpr hX2).trans hN
  obtain ⟨Q, m, hQp, hQx, hmQ, hlen, hblock⟩ := OMA.S18b.prime_block x a N f hx ha0.le hN2
    (fun i hi => (hf01 i hi).2) hmean
  have hmQ' : m * Q + Q ≤ N := by
    have : (m + 1) * Q = m * Q + Q := by ring
    omega
  have hok' : ok Q (fun i => f (m * Q + i)) := by
    refine ⟨fun i hi => hf01 _ (by omega), ?_⟩
    rintro ⟨u, v, hv, hAP⟩
    refine hfree ⟨m * Q + u, v, hv, fun j hj => ?_⟩
    obtain ⟨h1, h2⟩ := hAP j hj
    refine ⟨by omega, ?_⟩
    rw [add_assoc]
    exact h2
  obtain ⟨d, M, u, v, g, hpatch, hdD, hv, hprog, hM, hcorr⟩ :=
    rule Q (fun i => f (m * Q + i)) hQp hQx hok' hblock
  obtain ⟨w, P, φ, L, hw, hwi, hP, hφ, hsup, hlip, hL, hg⟩ := hpatch
  have hg0 : ∀ t, 0 ≤ g t := fun t => by
    rw [hg t]
    exact (OMA.S18t.tri d (fun i zz => aeval (Sum.elim (fun _ => (t : ℝ))
      (fun j : Fin i.val => (zz j : ℝ))) (P i)) φ (fun y => ⟨(hφ y).1, (hφ y).2⟩) hsup).1
  have hc1 : (1 - τ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  refine ⟨d, M, m * Q + u, v, g, ⟨w, P, φ, L, hw, hwi, hP, hφ, hsup, hlip, ?_, hg⟩, hdD, hv,
    ?_, ?_, ?_⟩
  · exact hL.trans (exp_le_exp.mpr (by linarith))
  · intro i hi
    have := hprog i hi
    omega
  · have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc exp (-((2 + x) ^ E)) * N ≤ exp (-((2 + x) ^ 2)) * N :=
          mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hNpos
      _ ≤ exp (-x) * Q := hlen
      _ ≤ M := hM
  · calc exp (-((2 + x) ^ E)) ≤ exp (-x) := exp_le_exp.mpr (by linarith)
      _ ≤ 𝔼 i : Fin M, (f (m * Q + (u + v * i.val)) - b) * g i.val := hcorr
      _ ≤ 𝔼 i : Fin M, (f (m * Q + u + v * i.val) - (1 - τ) ^ (k - 1) * b) * g i.val := by
          refine Finset.expect_le_expect fun i _ => ?_
          rw [add_assoc]
          have h7 : (1 - τ) ^ (k - 1) * b ≤ b := by nlinarith
          exact mul_le_mul_of_nonneg_right (by linarith) (hg0 _)
