import OMAStatements.S_arxiv_2504_21628
import Mathlib
open OMA.S_arxiv_2504_21628
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_21628.main) := by
  intro h
  rcases h (Fin 5) ⟨fun u v => u ≠ 4 ∧ u.val / 2 ≠ v.val / 2⟩ (by simp) (by simp) (by unfold InNonadjacentPair Adjacent deg; decide) with hp | ⟨hl, -⟩ | ⟨-, S, hS, -⟩
  · exact absurd (hp 3 (by simp) (by simp)) (by unfold HasCycleOfLength; decide +kernel)
  · exact absurd (hl 4 0 1 (by decide) (by decide)) (by simp [Adjacent])
  · simp at hS; omega
