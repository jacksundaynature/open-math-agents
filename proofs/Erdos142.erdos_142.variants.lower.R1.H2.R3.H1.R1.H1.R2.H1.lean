import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2
import Mathlib

namespace OMA.Tur

open Finset

theorem arithZ (n a D D' b : ℤ) (hb : 0 ≤ b) (hD' : D' + a ^ 2 ≤ D) (hn'0 : 0 ≤ n - a)
    (hD'n : n - a ≤ D') (h3 : (n - a) ^ 2 ≤ D' * b) : n ^ 2 ≤ D * (b + 1) := by
  have h4 : (n - a) ^ 2 ≤ (D - a ^ 2) * b :=
    h3.trans (mul_le_mul_of_nonneg_right (by linarith) hb)
  have ha2 : a ^ 2 ≤ D := by linarith
  have hD : 0 ≤ D := le_trans (sq_nonneg a) ha2
  rcases eq_or_lt_of_le ha2 with h | h
  · have hna : n = a := by linarith
    subst hna
    rw [← h]
    nlinarith [mul_nonneg (sq_nonneg n) hb]
  · by_contra hc
    push Not at hc
    have e : (D - a ^ 2) * (D * b + D - n ^ 2) - (D - n * a) ^ 2
        = D * ((D - a ^ 2) * b - (n - a) ^ 2) := by ring
    have h5 : 0 ≤ D * ((D - a ^ 2) * b - (n - a) ^ 2) := mul_nonneg hD (by linarith)
    have h6 : (D - a ^ 2) * (D * b + D - n ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith [sq_nonneg (D - n * a)]

theorem arithN (n a D' b n' m : ℕ) (h0 : n' + a = n) (hD' : n' ≤ D')
    (h2 : D' + a ^ 2 ≤ n + 2 * m) (h3 : n' ^ 2 ≤ D' * b) : n ^ 2 ≤ (n + 2 * m) * (b + 1) := by
  have hn' : (n' : ℤ) = n - a := by
    have : (n' : ℤ) + a = n := by exact_mod_cast h0
    linarith
  have h := arithZ n a (n + 2 * m) D' b (by positivity) (by exact_mod_cast h2)
    (by rw [← hn']; positivity) (by rw [← hn']; exact_mod_cast hD')
    (by rw [← hn']; exact_mod_cast h3)
  exact_mod_cast h

theorem degsum {V : Type} [DecidableEq V] (A R : Finset V) (E F : Finset (V × V))
    (hF : ∀ e ∈ E, (e.1 ∈ R ∨ e.2 ∈ R) → e ∈ F) :
    ∑ u ∈ R, (A.filter (fun w => (u, w) ∈ E ∨ (w, u) ∈ E)).card ≤ 2 * F.card := by
  have h1 : ∀ u ∈ R, (A.filter (fun w => (u, w) ∈ E ∨ (w, u) ∈ E)).card ≤
      (F.filter (fun e => e.1 = u)).card + (F.filter (fun e => e.2 = u)).card := by
    intro u hu
    have hsub : A.filter (fun w => (u, w) ∈ E ∨ (w, u) ∈ E) ⊆
        (F.filter (fun e => e.1 = u)).image Prod.snd ∪
          (F.filter (fun e => e.2 = u)).image Prod.fst := by
      intro w hw
      rw [mem_filter] at hw
      rw [mem_union, mem_image, mem_image]
      rcases hw.2 with h | h
      · exact Or.inl ⟨(u, w), mem_filter.mpr ⟨hF _ h (Or.inl hu), rfl⟩, rfl⟩
      · exact Or.inr ⟨(w, u), mem_filter.mpr ⟨hF _ h (Or.inr hu), rfl⟩, rfl⟩
    exact (card_le_card hsub).trans
      ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
  have h2 := card_filter_le F (fun e => e.1 ∈ R)
  have h3 := card_filter_le F (fun e => e.2 ∈ R)
  calc ∑ u ∈ R, (A.filter (fun w => (u, w) ∈ E ∨ (w, u) ∈ E)).card
      ≤ ∑ u ∈ R, ((F.filter (fun e => e.1 = u)).card + (F.filter (fun e => e.2 = u)).card) :=
        sum_le_sum h1
    _ = (F.filter (fun e => e.1 ∈ R)).card + (F.filter (fun e => e.2 ∈ R)).card := by
        rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter]
    _ ≤ 2 * F.card := by omega

theorem turan {V : Type} [DecidableEq V] : ∀ (n : ℕ) (A : Finset V) (E : Finset (V × V)),
    A.card = n → (∀ e ∈ E, e.1 ≠ e.2) →
    ∃ B ⊆ A, A.card ^ 2 ≤ (A.card + 2 * E.card) * B.card ∧ ∀ e ∈ E, e.1 ∈ B → e.2 ∉ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A E hA hE
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, subset_rfl, by simp, by simp⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_image A
    (fun u => (A.filter (fun w => (u, w) ∈ E ∨ (w, u) ∈ E)).card) hne
  obtain ⟨Nv, hNv⟩ : ∃ Nv, Nv = A.filter (fun w => (v, w) ∈ E ∨ (w, v) ∈ E) := ⟨_, rfl⟩
  have hvN : v ∉ Nv := by
    intro h
    rw [hNv, mem_filter] at h
    rcases h.2 with h | h <;> exact hE _ h rfl
  obtain ⟨R, hR⟩ : ∃ R, R = insert v Nv := ⟨_, rfl⟩
  have hRA : R ⊆ A := by
    rw [hR, hNv]
    exact insert_subset hv (filter_subset _ _)
  obtain ⟨A', hA'⟩ : ∃ A', A' = A \ R := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = E.filter (fun e => e.1 ∈ A' ∧ e.2 ∈ A') := ⟨_, rfl⟩
  have hRcard : R.card = Nv.card + 1 := by rw [hR]; exact card_insert_of_notMem hvN
  have hA'card : A'.card + R.card = A.card := by rw [hA']; exact card_sdiff_add_card_eq_card hRA
  have hA'A : A' ⊆ A := by rw [hA']; exact sdiff_subset
  have hA'R : ∀ x ∈ A', x ∉ R := fun x hx => by rw [hA'] at hx; exact (mem_sdiff.mp hx).2
  obtain ⟨B', hB'A, hB'card, hB'ind⟩ := ih A'.card (by omega) A' E' rfl
    (fun e he => hE e (by rw [hE'] at he; exact (mem_filter.mp he).1))
  have hvB' : v ∉ B' := fun h => hA'R v (hB'A h) (by rw [hR]; exact mem_insert_self _ _)
  refine ⟨insert v B', insert_subset hv (hB'A.trans hA'A), ?_, ?_⟩
  · have hd2 : R.card * Nv.card + 2 * E'.card ≤ 2 * E.card := by
      have h := degsum A R E (E.filter (fun e => ¬ (e.1 ∈ A' ∧ e.2 ∈ A')))
        (fun e he h => mem_filter.mpr ⟨he, fun hc => by
          rcases h with h | h
          · exact hA'R _ hc.1 h
          · exact hA'R _ hc.2 h⟩)
      have h2 : R.card * Nv.card ≤
          ∑ u ∈ R, (A.filter (fun w => (u, w) ∈ E ∨ (w, u) ∈ E)).card := by
        calc R.card * Nv.card = ∑ _u ∈ R, Nv.card := by simp
          _ ≤ _ := sum_le_sum (fun u hu => by rw [hNv]; exact hmin u (hRA hu))
      have h3 := card_filter_add_card_filter_not (s := E) (fun e => e.1 ∈ A' ∧ e.2 ∈ A')
      rw [← hE'] at h3
      omega
    rw [card_insert_of_notMem hvB']
    have hR2 : R.card ^ 2 = R.card * Nv.card + R.card := by rw [hRcard]; ring
    exact arithN A.card R.card (A'.card + 2 * E'.card) B'.card A'.card E.card hA'card
      (by omega) (by rw [hR2]; omega) hB'card
  · intro e he h1 h2
    rw [mem_insert] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hE e he (h1.trans h2.symm)
    · apply hA'R _ (hB'A h2)
      rw [hR, hNv]
      apply mem_insert_of_mem
      rw [mem_filter]
      refine ⟨hA'A (hB'A h2), Or.inl ?_⟩
      rw [← h1]
      exact he
    · apply hA'R _ (hB'A h1)
      rw [hR, hNv]
      apply mem_insert_of_mem
      rw [mem_filter]
      refine ⟨hA'A (hB'A h1), Or.inr ?_⟩
      rw [← h2]
      exact he
    · exact hB'ind e (by rw [hE']; exact mem_filter.mpr ⟨he, hB'A h1, hB'A h2⟩) h1 h2

end OMA.Tur

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2.H1 := by
  classical
  intro V A E hE
  exact OMA.Tur.turan A.card A E rfl hE
