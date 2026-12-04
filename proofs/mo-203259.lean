import OMAStatements.S_mo_203259
import Mathlib
open OMA.S_mo_203259
theorem OMA.solution : type_of% @OMA.S_mo_203259.main := by
  classical
  refine fun N A _ _ K => ⟨fun h => ?_, fun ⟨T, L, ht, hl, h⟩ s => ⟨fun ⟨g, a⟩ => h s g a ▸ mul_nonneg ((ht s).1 g) ((hl s g).1 a), by simp [Fintype.sum_prod_type, h, ← Finset.mul_sum, (hl s _).2, (ht s).2]⟩⟩
  have h0 s g : 0 ≤ ∑ a, K s (g, a) := Finset.sum_nonneg fun a _ => (h s).1 _
  refine ⟨fun s g => ∑ a, K s (g, a), fun s g a => if ∑ b, K s (g, b) = 0 then if a = s.2 then 1 else 0 else K s (g, a) / ∑ b, K s (g, b), fun s => ⟨h0 s, by rw [← Fintype.sum_prod_type]; exact (h s).2⟩, fun s g => ?_, fun s g a => ?_⟩ <;> by_cases e : ∑ b, K s (g, b) = 0 <;> simp only [e, if_true, if_false]
  · exact ⟨fun a => by positivity, by simp⟩
  · exact ⟨fun a => div_nonneg ((h s).1 _) (h0 s g), by rw [← Finset.sum_div, div_self e]⟩
  · rw [zero_mul]; exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => (h s).1 (g, b)).1 e a (Finset.mem_univ a)
  · rw [mul_div_cancel₀ _ e]
