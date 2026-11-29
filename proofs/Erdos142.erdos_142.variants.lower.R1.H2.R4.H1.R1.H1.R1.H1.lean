import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1
import Mathlib

namespace AgGd

lemma gstep {α β : Type*} (S : Finset β) (hS : S.Nonempty) (U : Finset α) (cov : β → α → Prop)
    [∀ b, DecidablePred (cov b)] [∀ u, DecidablePred (fun b => cov b u)] (m : ℕ)
    (h : ∀ u ∈ U, m ≤ (S.filter (fun b => cov b u)).card) :
    ∃ s ∈ S, U.card * m ≤ S.card * (U.filter (cov s)).card := by
  have hsum : U.card * m ≤ ∑ s ∈ S, (U.filter (cov s)).card := by
    have e : ∑ s ∈ S, (U.filter (cov s)).card = ∑ u ∈ U, (S.filter (fun b => cov b u)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [e]
    have := Finset.card_nsmul_le_sum U _ m h
    simpa [smul_eq_mul] using this
  by_contra hne
  push Not at hne
  have hlt : ∑ s ∈ S, S.card * (U.filter (cov s)).card < ∑ s ∈ S, U.card * m :=
    Finset.sum_lt_sum_of_nonempty hS hne
  rw [Finset.sum_const, ← Finset.mul_sum, smul_eq_mul] at hlt
  have := Nat.mul_le_mul_left S.card hsum
  omega

lemma sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1.H1 := by
  intro p hp E U
  classical
  have : NeZero p := ⟨hp.ne'⟩
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hcard : (Finset.univ : Finset (ZMod p)).card = p := by
    rw [Finset.card_univ, ZMod.card]
  obtain ⟨s, -, hs⟩ := gstep (Finset.univ : Finset (ZMod p)) Finset.univ_nonempty U
    (fun t x => x + t ∈ E) E.card
    (fun u _ => by
      have hinj : Function.Injective (fun a : ZMod p => a - u) := sub_left_injective
      rw [← Finset.card_image_of_injective E hinj]
      apply Finset.card_le_card
      intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      simpa using ha)
  refine ⟨s, ?_⟩
  rw [hcard] at hs
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun x => x + s ∈ E)
  set c := (U.filter (fun x => x + s ∈ E)).card
  set c' := (U.filter (fun x => ¬ x + s ∈ E)).card
  have h1 : (U.card : ℝ) * E.card ≤ p * c := by exact_mod_cast hs
  have h2 : (c : ℝ) + c' = U.card := by exact_mod_cast hsplit
  have h3 : (U.card : ℝ) * (E.card / p) ≤ c := by
    rw [← mul_div_assoc, div_le_iff₀ hpr]; linarith
  nlinarith

end AgGd

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1.H1 := AgGd.sol
