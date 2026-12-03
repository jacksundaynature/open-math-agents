import OMAStatements.S_mo_363264
import Mathlib

open OMA.S_mo_363264

namespace MO363264
def Pf : ℕ → PartOrd.{0}
  | 0 => PartOrd.of (Set ℕ)
  | 2 => PartOrd.of ℕᵒᵈ
  | _ => PartOrd.of PUnit

lemma dist_sub (P : Type) [PartialOrder P] [Subsingleton P] (κ : Cardinal.{0}) :
    distributive P κ := by
  intro I _ D hD p
  refine ⟨p, le_rfl, Set.mem_iInter.2 fun i => ?_⟩
  obtain ⟨q, -, hq⟩ := (hD i).1 p
  rwa [Subsingleton.elim q p] at hq

lemma dist_two (P : Type) [PartialOrder P] : distributive P (Order.succ 1) := by
  intro I hI D hD p
  rw [Order.lt_succ_iff, Cardinal.le_one_iff_subsingleton] at hI
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨p, le_rfl, by simp⟩
  · obtain ⟨i⟩ := h
    obtain ⟨q, hq, hqi⟩ := (hD i).1 p
    exact ⟨q, hq, Set.mem_iInter.2 fun j => by rwa [Subsingleton.elim j i]⟩

abbrev Q := (n : ℕ) → Pf (n + 1)

def val (f : Q) : ℕ := OrderDual.ofDual (f 1 : ℕᵒᵈ)

def upd (f : Q) (k : ℕ) : Q := fun n => match n with
  | 0 => f 0
  | 1 => (OrderDual.toDual k : ℕᵒᵈ)
  | n + 2 => f (n + 2)

lemma val_upd (f : Q) (k : ℕ) : val (upd f k) = k := rfl

lemma val_anti {f g : Q} (h : f ≤ g) : val g ≤ val f := h 1

lemma upd_le (f : Q) (k : ℕ) (hk : val f ≤ k) : upd f k ≤ f := by
  intro n
  match n with
  | 0 => exact le_rfl
  | 1 => exact hk
  | n + 2 => exact le_rfl

def q0 : Q := fun n => match n with
  | 0 => PUnit.unit
  | 1 => (OrderDual.toDual 0 : ℕᵒᵈ)
  | n + 2 => (PUnit.unit : PUnit)

end MO363264

open MO363264

theorem OMA.solution : type_of% @OMA.S_mo_363264.main := by
  intro h
  have key := h Pf (by
    intro n
    match n with
    | 0 => exact dist_sub (PUnit) _
    | 1 =>
      have e : Cardinal.mk (Pf 1) = 1 := Cardinal.mk_eq_one PUnit
      rw [e]; exact dist_two (ℕᵒᵈ)
    | _ + 2 => exact dist_sub (PUnit) _)
  have hlt : Cardinal.mk ℕ < Cardinal.mk (Pf 0) := by
    show Cardinal.mk ℕ < Cardinal.mk (Set ℕ)
    rw [Cardinal.mk_set]; exact Cardinal.cantor _
  obtain ⟨q, -, hq⟩ := key ℕ hlt (fun k => {f | k ≤ val f}) (by
    intro k
    refine ⟨fun p => ⟨upd p (max k (val p)), upd_le _ _ (le_max_right _ _), ?_⟩, ?_⟩
    · show k ≤ val (upd p (max k (val p)))
      rw [val_upd]; exact le_max_left _ _
    · intro a b hab ha
      exact le_trans ha (val_anti hab)) q0
  have := Set.mem_iInter.1 hq (val q + 1)
  exact absurd this (by simp)
