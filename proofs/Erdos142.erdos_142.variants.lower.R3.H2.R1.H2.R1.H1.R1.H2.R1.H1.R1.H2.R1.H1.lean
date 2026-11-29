import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
open Real MvPolynomial Set
open scoped NNReal BigOperators

namespace OMA.S14K

lemma kernel_range (d : ℕ) (Q : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) :
    0 ≤ (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) - Q i (fun j => z (j.castLE i.isLt.le)))) ∧
    (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) - Q i (fun j => z (j.castLE i.isLt.le)))) ≤ 1 := by
  have uniq : ∀ b c : Fin d → ℤ, φ (fun i => (b i : ℝ) - Q i (fun j => b (j.castLE i.isLt.le))) ≠ 0 →
      φ (fun i => (c i : ℝ) - Q i (fun j => c (j.castLE i.isLt.le))) ≠ 0 → c = b := by
    intro b c hb hc
    have key : ∀ n : ℕ, ∀ i : Fin d, i.val = n → c i = b i := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi
        have hpre : (fun j : Fin i.val => c (j.castLE i.isLt.le)) = fun j => b (j.castLE i.isLt.le) := by
          funext j
          exact ih j.val (hi ▸ j.isLt) _ rfl
        have h1 : |(b i : ℝ) - Q i (fun j => b (j.castLE i.isLt.le))| ≤ 1/4 := hs _ hb i
        have h2 : |(c i : ℝ) - Q i (fun j => c (j.castLE i.isLt.le))| ≤ 1/4 := hs _ hc i
        rw [hpre] at h2
        rw [abs_le] at h1 h2
        have h3 : |((c i - b i : ℤ) : ℝ)| < 1 := by
          rw [abs_lt]
          push_cast
          constructor <;> linarith
        have h4 : |c i - b i| < 1 := by exact_mod_cast h3
        have h5 := Int.abs_lt_one_iff.mp h4
        omega
    exact funext fun i => key i.val i rfl
  by_cases hex : ∃ b : Fin d → ℤ, φ (fun i => (b i : ℝ) - Q i (fun j => b (j.castLE i.isLt.le))) ≠ 0
  · obtain ⟨b, hb⟩ := hex
    rw [tsum_eq_single b (fun c hc => by
      by_contra hne
      exact hc (uniq b c hb hne))]
    exact h01 _
  · simp only [not_exists, not_not] at hex
    simp only [hex, tsum_zero]
    exact ⟨le_rfl, zero_le_one⟩

end OMA.S14K

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hk patch r U g hpatch N f x a hscore
  dsimp only [patch] at hpatch
  obtain ⟨w, Pp, φ, L, -, -, -, hφ, hsup, -, -, hg⟩ := hpatch
  have hgr : ∀ t : ℕ, 0 ≤ g t ∧ g t ≤ 1 := by
    intro t
    rw [hg t]
    exact OMA.S14K.kernel_range r
      (fun i z => aeval (Sum.elim (fun _ => (t:ℝ)) (fun u : Fin i.val => (z u : ℝ))) (Pp i)) φ hφ hsup
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    simp at hscore
    linarith [exp_pos (-x)]
  haveI : NeZero N := ⟨hN.ne'⟩
  set μ := 𝔼 j : Fin N, f j.val with hμ
  set G := 𝔼 i : Fin N, g i.val with hG
  have hG0 : 0 ≤ G := Finset.expect_nonneg fun i _ => (hgr i.val).1
  have hG1 : G ≤ 1 := by
    have : G ≤ 𝔼 i : Fin N, (1:ℝ) := Finset.expect_le_expect fun i _ => (hgr i.val).2
    rwa [Finset.expect_const Finset.univ_nonempty] at this
  have hlin : (𝔼 i : Fin N, (f i.val - a) * g i.val) =
      (𝔼 i : Fin N, (f i.val - μ) * g i.val) + (μ - a) * G := by
    rw [hG, Finset.mul_expect, ← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun i _ => ?_
    ring
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have he : exp (-(x+1)) ≤ exp (-x) / 2 := by
    rw [neg_add, exp_add, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  have hx := exp_pos (-x)
  rw [hlin] at hscore
  by_cases hs : μ - a ≤ 0
  · have : (μ - a) * G ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs hG0
    linarith
  · have : (μ - a) * G ≤ μ - a := mul_le_of_le_one_right (by linarith) hG1
    linarith
