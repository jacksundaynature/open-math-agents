import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1.H2 := by
  classical
  intro A hS
  set S := (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2) with hSdef
  set r : ℕ → ℕ := fun s => ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s)).card with hr
  set E := (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card with hE
  have h1 : ∑ s ∈ S, r s = A.card ^ 2 := by
    rw [pow_two, ← card_product]
    exact (card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem _ hp)).symm
  have h2 : E = ∑ s ∈ S, r s ^ 2 := by
    rw [hE, card_eq_sum_card_fiberwise (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2) (t := S)
      (fun q hq => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hq).1).1)]
    refine sum_congr rfl (fun s _ => ?_)
    rw [pow_two, hr, ← card_product]
    congr 1
    ext q
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, e⟩
      exact ⟨⟨a, e⟩, ⟨b, by omega⟩⟩
    · rintro ⟨⟨a, e⟩, ⟨b, e'⟩⟩
      exact ⟨⟨⟨a, b⟩, by omega⟩, e⟩
  have h3 : (A.card ^ 2) ^ 2 ≤ S.card * E := by
    rw [← h1, h2]
    exact sq_sum_le_card_mul_sum_sq
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]; simp
  have h4 : A.card ^ 8 ≤ A.card ^ 3 * E ^ 2 := by
    calc A.card ^ 8 = ((A.card ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (S.card * E) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = S.card ^ 2 * E ^ 2 := by ring
      _ ≤ A.card ^ 3 * E ^ 2 := Nat.mul_le_mul_right _ hS
  have h5 : A.card ^ 3 * A.card ^ 5 ≤ A.card ^ 3 * E ^ 2 := by
    calc A.card ^ 3 * A.card ^ 5 = A.card ^ 8 := by ring
      _ ≤ _ := h4
  exact Nat.le_of_mul_le_mul_left h5 (by positivity)
