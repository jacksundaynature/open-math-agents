import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.MK
open Finset

theorem markov {ι : Type*} [Fintype ι] (a : ι → ℝ) (M η : ℝ) (hM : 0 < M) (hη : 0 ≤ η)
    (ha : ∀ i, a i ≤ M) (hs : (Fintype.card ι : ℝ) * M * η ≤ ∑ i, a i) :
    ∃ H : Finset ι, (Fintype.card ι : ℝ) * η / 2 ≤ (H.card : ℝ) ∧ ∀ i ∈ H, M * η / 2 ≤ a i := by
  classical
  refine ⟨univ.filter (fun i => M * η / 2 ≤ a i), ?_, fun i hi => (mem_filter.mp hi).2⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun i => M * η / 2 ≤ a i) a
  have h0 : 0 ≤ M * η / 2 := by positivity
  have h1 : ∑ i ∈ univ.filter (fun i => M * η / 2 ≤ a i), a i ≤
      ((univ.filter (fun i => M * η / 2 ≤ a i)).card : ℝ) * M := by
    calc ∑ i ∈ univ.filter (fun i => M * η / 2 ≤ a i), a i
        ≤ ∑ _i ∈ univ.filter (fun i => M * η / 2 ≤ a i), M := Finset.sum_le_sum fun i _ => ha i
      _ = _ := by simp
  have h2 : ∑ i ∈ univ.filter (fun i => ¬ M * η / 2 ≤ a i), a i ≤
      (Fintype.card ι : ℝ) * (M * η / 2) := by
    calc ∑ i ∈ univ.filter (fun i => ¬ M * η / 2 ≤ a i), a i
        ≤ ∑ _i ∈ univ.filter (fun i => ¬ M * η / 2 ≤ a i), M * η / 2 :=
          Finset.sum_le_sum fun i hi => le_of_lt (not_le.mp (mem_filter.mp hi).2)
      _ = ((univ.filter (fun i => ¬ M * η / 2 ≤ a i)).card : ℝ) * (M * η / 2) := by simp
      _ ≤ (Fintype.card ι : ℝ) * (M * η / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ h0
          exact_mod_cast (card_le_univ _)
  have h3 : (Fintype.card ι : ℝ) * η / 2 * M ≤
      ((univ.filter (fun i => M * η / 2 ≤ a i)).card : ℝ) * M := by
    nlinarith
  exact le_of_mul_le_mul_right h3 hM

theorem nbound {q : ℕ} [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) (ξ : ZMod q) :
    ‖∑ x : ZMod q, ((g x : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ≤
      (q : ℝ) ^ 2 := by
  have hb : ‖∑ x : ZMod q, ((g x : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (q : ℂ))‖ ≤ q := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x : ZMod q, ‖((g x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (q : ℂ))‖
        ≤ ∑ _x : ZMod q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have he : Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (q : ℂ)) =
              ZMod.stdAddChar (x * ξ) := by
            rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
          rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, ZMod.stdAddChar_apply,
            Circle.norm_coe, mul_one]
          exact hg x
      _ = q := by simp
  have h0 : 0 ≤ ‖∑ x : ZMod q, ((g x : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (q : ℂ))‖ := norm_nonneg _
  exact pow_le_pow_left₀ h0 hb 2

end OMA.MK


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro q _ f ξ η hf hη hyp
  have hq : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
  have h1 : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b ha hb => by
    rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
  have hb : ∀ p : ZMod q × ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ p.1 p.2).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ≤
      (q : ℝ) ^ 2 := fun p =>
    OMA.MK.nbound (fun x => f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2))
      (fun x => h1 _ _ (h1 _ _ (h1 _ _ (hf _) (hf _)) (hf _)) (hf _)) (ξ p.1 p.2)
  obtain ⟨H, hH1, hH2⟩ := OMA.MK.markov (fun p : ZMod q × ZMod q =>
      ‖∑ x : ZMod q, ((f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ p.1 p.2).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2)
    ((q : ℝ) ^ 2) η (by positivity) hη hb (by
      have hc : (Fintype.card (ZMod q × ZMod q) : ℝ) * (q : ℝ) ^ 2 * η = (q : ℝ) ^ 4 * η := by
        rw [Fintype.card_prod, ZMod.card]
        push_cast
        ring
      rw [hc, Fintype.sum_prod_type]
      exact hyp)
  have hc2 : (Fintype.card (ZMod q × ZMod q) : ℝ) = (q : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [hc2] at hH1
  exact ⟨H, hH1, hH2⟩
