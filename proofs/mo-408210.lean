import OMAStatements.S_mo_408210
import Mathlib
open OMA.S_mo_408210

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408210.main) := by
  classical
  intro h
  let b := (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ)).map (LinearEquiv.ofTop (fixed (⊤ : Subgroup (Multiplicative ℤ)) ⊥ 1 (Representation.trivial ℂ _ _)) (eq_top_iff.2 fun w _ a => rfl)).symm
  have := h _ _ ⊤ ⊥ (by simp) (isOpen_discrete _) (by simp) _ (fun _ => isOpen_discrete _) ⟨ℕ, inferInstance, ⟨Finsupp.basisSingleOne⟩⟩ 1 ℕ b
  obtain ⟨m, hm⟩ : b.constr ℂ (fun _ => (1 : ℂ)) ∈ LinearMap.range b.toDual := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    simp [Function.comp_def, b.coe_toDual_self, this]
  exact Set.infinite_univ ((b.repr m).support.finite_toSet.subset fun i _ => by simp [← b.toDual_apply_left, hm])
