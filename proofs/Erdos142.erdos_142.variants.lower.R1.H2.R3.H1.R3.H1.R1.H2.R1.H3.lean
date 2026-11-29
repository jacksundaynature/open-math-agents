import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R1
import Mathlib

namespace OMA.U2
open Finset

theorem orth {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    ∑ r : ZMod p, (ZMod.stdAddChar (N := p)) (r * t) = if t = 0 then (p : ℂ) else 0 := by
  classical
  have := AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p)
  simpa [ZMod.card] using this

theorem orth' {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    ∑ r : ZMod p, (ZMod.stdAddChar (N := p)) (t * r) = if t = 0 then (p : ℂ) else 0 := by
  rw [← orth t]
  exact sum_congr rfl fun r _ => by rw [mul_comm]

theorem parseval {p : ℕ} [Fact p.Prime] (c : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ a : ZMod p, (c a : ℂ) * (ZMod.stdAddChar (N := p)) (a * r)‖ ^ 2 =
      p * ∑ a, c a ^ 2 := by
  classical
  have key : ∑ r : ZMod p,
      ((‖∑ a : ZMod p, (c a : ℂ) * (ZMod.stdAddChar (N := p)) (a * r)‖ ^ 2 : ℝ) : ℂ) =
      ((p * ∑ a, c a ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ r : ZMod p,
        ((‖∑ a : ZMod p, (c a : ℂ) * (ZMod.stdAddChar (N := p)) (a * r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ∑ b, (c a : ℂ) * c b * (ZMod.stdAddChar (N := p)) (r * (a - b)) := by
      intro r
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, mul_mul_mul_comm,
        ← AddChar.map_add_eq_mul]
      congr 2
      ring
    have h2 : ∀ a : ZMod p, ∑ r : ZMod p, ∑ b,
        (c a : ℂ) * c b * (ZMod.stdAddChar (N := p)) (r * (a - b)) = p * (c a : ℂ) ^ 2 := by
      intro a
      rw [sum_comm]
      simp_rw [← mul_sum, orth, sub_eq_zero]
      simp [pow_two]
      ring
    simp_rw [h1]
    rw [sum_comm]
    simp_rw [h2]
    push_cast
    rw [mul_sum]
  exact_mod_cast key

theorem re_char {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    ((ZMod.stdAddChar (N := p)) z).re = Real.cos (2 * Real.pi * ((z.val : ℕ) : ℝ) / (p : ℝ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have e : (2 * (Real.pi : ℂ) * Complex.I * ((z.val : ℕ) : ℂ) / (p : ℂ)) =
      ((2 * Real.pi * ((z.val : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_ofReal_mul_I_re]

theorem bog {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p)) (hH : H.Nonempty) :
    ∃ Λ : Finset (ZMod p),
      (Λ.card : ℝ) ≤ (p : ℝ) ^ 2 / (H.card : ℝ) ^ 2 ∧
      ∀ x : ZMod p,
        (∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) →
        ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H, a + b - c - d = x := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set n : ℝ := (H.card : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast card_pos.mpr hH
  have hnp : n ≤ p := by
    rw [hn]
    have := card_le_univ H
    rw [ZMod.card] at this
    exact_mod_cast this
  set F : ZMod p → ℂ := fun γ => ∑ a ∈ H, (ZMod.stdAddChar (N := p)) (a * γ) with hF
  set w : ZMod p → ℝ := fun γ => ‖F γ‖ ^ 2 with hw
  have hw_nn : ∀ γ, 0 ≤ w γ := fun γ => by rw [hw]; positivity
  have hw_sum : ∑ γ, w γ = p * n := by
    have h := parseval (p := p) (fun a => if a ∈ H then (1 : ℝ) else 0)
    have e1 : ∀ r : ZMod p, ∑ a : ZMod p, (((if a ∈ H then (1 : ℝ) else 0) : ℝ) : ℂ) *
        (ZMod.stdAddChar (N := p)) (a * r) = F r := by
      intro r
      rw [hF]
      simp only
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun a => a ∈ H)]
      have z1 : ∑ a ∈ univ.filter (fun a => ¬ a ∈ H), (((if a ∈ H then (1 : ℝ) else 0) : ℝ) : ℂ) *
          (ZMod.stdAddChar (N := p)) (a * r) = 0 := by
        refine sum_eq_zero fun a ha => ?_
        rw [if_neg (mem_filter.mp ha).2]
        simp
      rw [z1, add_zero]
      have z2 : univ.filter (fun a => a ∈ H) = H := by ext a; simp
      rw [z2]
      refine sum_congr rfl fun a ha => ?_
      rw [if_pos ha]
      simp
    simp_rw [e1] at h
    rw [hw]
    simp only
    rw [h]
    congr 1
    simp [hn]
  have hw0 : w 0 = n ^ 2 := by
    rw [hw, hF]
    simp [hn]
  set Λ := univ.filter (fun γ : ZMod p => n ^ 3 ≤ p * w γ) with hΛ
  have h0Λ : (0 : ZMod p) ∈ Λ := by
    rw [hΛ, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [hw0]
    nlinarith [pow_pos hn0 2]
  refine ⟨Λ, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have h1 : (Λ.card : ℝ) * n ^ 3 ≤ ∑ γ ∈ Λ, p * w γ := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun γ hγ => (mem_filter.mp hγ).2
    have h2 : ∑ γ ∈ Λ, p * w γ ≤ p * (p * n) := by
      rw [← mul_sum, ← hw_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun γ _ _ => hw_nn γ)) hp.le
    have h3 : (Λ.card : ℝ) * n ^ 2 * n ≤ p ^ 2 * n := by nlinarith
    exact le_of_mul_le_mul_right h3 hn0
  · intro x hx
    by_contra hcon
    push_neg at hcon
    -- the quadruple identity
    have hid : ∀ γ : ZMod p, ((w γ : ℝ) : ℂ) ^ 2 * (ZMod.stdAddChar (N := p)) (-(x * γ)) =
        ∑ q ∈ H ×ˢ H ×ˢ H ×ˢ H, (ZMod.stdAddChar (N := p))
          (γ * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2 - x)) := by
      intro γ
      have hterm : ∀ a b c d : ZMod p, (ZMod.stdAddChar (N := p)) (γ * (a + b - c - d - x)) =
          (ZMod.stdAddChar (N := p)) (a * γ) * (ZMod.stdAddChar (N := p)) (b * γ) *
          (ZMod.stdAddChar (N := p)) (-(c * γ)) * (ZMod.stdAddChar (N := p)) (-(d * γ)) *
          (ZMod.stdAddChar (N := p)) (-(x * γ)) := by
        intro a b c d
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
          ← AddChar.map_add_eq_mul]
        congr 1
        ring
      rw [sum_product]
      simp_rw [sum_product, hterm]
      have hconj : (starRingEnd ℂ) (F γ) = ∑ c ∈ H, (ZMod.stdAddChar (N := p)) (-(c * γ)) := by
        rw [hF]
        simp only
        rw [map_sum]
        exact sum_congr rfl fun c _ => (AddChar.map_neg_eq_conj _ _).symm
      have hwc : ((w γ : ℝ) : ℂ) = F γ * (starRingEnd ℂ) (F γ) := by
        rw [hw]
        simp only
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
      rw [hwc, hconj, hF]
      simp only
      simp only [← mul_sum, ← sum_mul]
      ring
    have htot : ∑ γ : ZMod p, ((w γ : ℝ) : ℂ) ^ 2 * (ZMod.stdAddChar (N := p)) (-(x * γ)) = 0 := by
      simp_rw [hid]
      rw [sum_comm]
      refine sum_eq_zero fun q hq => ?_
      rw [orth]
      simp only [mem_product] at hq
      have := hcon q.1 hq.1 q.2.1 hq.2.1 q.2.2.1 hq.2.2.1 q.2.2.2 hq.2.2.2
      rw [if_neg (sub_ne_zero.mpr this)]
    set c : ZMod p → ℝ := fun γ => Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)) with hc
    have hre : ∑ γ : ZMod p, w γ ^ 2 * c γ = 0 := by
      have := congr_arg Complex.re htot
      rw [Complex.re_sum, Complex.zero_re] at this
      rw [← this]
      refine sum_congr rfl fun γ _ => ?_
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, AddChar.map_neg_eq_conj, Complex.conj_re,
        re_char]
    have hc0 : c 0 = 1 := by simp [hc]
    have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun γ : ZMod p => n ^ 3 ≤ p * w γ)
      (fun γ => w γ ^ 2 * c γ)
    rw [hre] at hsplit
    have hA : n ^ 4 ≤ ∑ γ ∈ Λ, w γ ^ 2 * c γ := by
      have h1 : w 0 ^ 2 * c 0 ≤ ∑ γ ∈ Λ, w γ ^ 2 * c γ :=
        single_le_sum (f := fun γ => w γ ^ 2 * c γ)
          (fun γ hγ => mul_nonneg (sq_nonneg _) (hx γ hγ)) h0Λ
      rw [hw0, hc0] at h1
      nlinarith
    have hBsum : ∑ γ ∈ univ.filter (fun γ : ZMod p => ¬ n ^ 3 ≤ p * w γ), w γ ≤ p * n - n ^ 2 := by
      have h1 := Finset.sum_filter_add_sum_filter_not univ (fun γ : ZMod p => n ^ 3 ≤ p * w γ) w
      rw [hw_sum] at h1
      have h2 : w 0 ≤ ∑ γ ∈ Λ, w γ := single_le_sum (fun γ _ => hw_nn γ) h0Λ
      rw [hw0] at h2
      linarith
    have hB : -(n ^ 3 / p * (p * n - n ^ 2)) ≤
        ∑ γ ∈ univ.filter (fun γ : ZMod p => ¬ n ^ 3 ≤ p * w γ), w γ ^ 2 * c γ := by
      have h1 : ∑ γ ∈ univ.filter (fun γ : ZMod p => ¬ n ^ 3 ≤ p * w γ), -(n ^ 3 / p * w γ) ≤
          ∑ γ ∈ univ.filter (fun γ : ZMod p => ¬ n ^ 3 ≤ p * w γ), w γ ^ 2 * c γ := by
        refine sum_le_sum fun γ hγ => ?_
        have hlt : p * w γ < n ^ 3 := not_le.mp (mem_filter.mp hγ).2
        have hwle : w γ ≤ n ^ 3 / p := by
          rw [le_div_iff₀ hp]; linarith
        have hcge : -1 ≤ c γ := Real.neg_one_le_cos _
        have h3 : w γ ^ 2 ≤ n ^ 3 / p * w γ := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hwle (hw_nn γ)
        nlinarith [sq_nonneg (w γ)]
      refine le_trans ?_ h1
      rw [sum_neg_distrib, ← mul_sum, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hBsum (by positivity)
    have key : n ^ 3 / p * (p * n - n ^ 2) = n ^ 4 - n ^ 5 / p := by
      field_simp
    have hpos : 0 < n ^ 5 / p := by positivity
    rw [key] at hB
    linarith

end OMA.U2

namespace OMA.Dir
open Finset

theorem cos_nonneg_of_small {p : ℕ} [Fact p.Prime] (n : ℤ) (h : 4 * |n| ≤ (p : ℤ)) :
    0 ≤ Real.cos (2 * Real.pi * ((((n : ZMod p)).val : ℕ) : ℝ) / (p : ℝ)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (((n : ZMod p).val : ℤ)) = n + p * k := by
    have h0 : ((((n : ZMod p).val : ℤ) - n : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨k, hk⟩ := h0
    exact ⟨k, by linarith⟩
  have e : (((n : ZMod p).val : ℕ) : ℝ) = n + p * k := by exact_mod_cast hk
  rw [e]
  have e2 : 2 * Real.pi * ((n : ℝ) + p * k) / p = 2 * Real.pi * n / p + k * (2 * Real.pi) := by
    field_simp
  rw [e2, Real.cos_add_int_mul_two_pi]
  have h' : (4 : ℝ) * |(n : ℝ)| ≤ p := by exact_mod_cast h
  have hn := abs_le.mp (le_refl |(n : ℝ)|)
  have hpi := Real.pi_pos
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · rw [le_div_iff₀ hp]
    nlinarith
  · rw [div_le_iff₀ hp]
    nlinarith

end OMA.Dir

namespace OMA.Dir
open Finset

theorem bohr_size {p : ℕ} [Fact p.Prime] (Λ : Finset (ZMod p)) :
    (p : ℝ) / (4 : ℝ) ^ Λ.card ≤
      (((Finset.univ : Finset (ZMod p)).filter
        (fun x => ∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))).card : ℝ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  set T := Fintype.piFinset (fun _ : {γ // γ ∈ Λ} => range 4) with hT
  have hTcard : T.card = 4 ^ Λ.card := by simp [hT]
  have hTne : T.Nonempty := ⟨fun _ => 0, by simp [hT]⟩
  obtain ⟨β, -, hle⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := (univ : Finset (ZMod p))) (t := T) (f := fun x γ => (x * γ.1).val * 4 / p)
    (b := (p : ℝ) / (4 : ℝ) ^ Λ.card)
    (by
      intro x _
      simp only [hT, Fintype.mem_piFinset, mem_range]
      intro γ
      exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) (by norm_num)))
    hTne
    (by
      rw [hTcard, nsmul_eq_mul, card_univ, ZMod.card]
      push_cast
      rw [mul_div_cancel₀ _ (by positivity)])
  have hpos : (0 : ℝ) < (p : ℝ) / (4 : ℝ) ^ Λ.card := by positivity
  have hcardpos : 0 < (univ.filter (fun x : ZMod p =>
      (fun γ : {γ // γ ∈ Λ} => (x * γ.1).val * 4 / p) = β)).card := by
    have := lt_of_lt_of_le hpos hle
    exact_mod_cast this
  obtain ⟨x₀, hx₀⟩ := card_pos.mp hcardpos
  have hx₀' := (mem_filter.mp hx₀).2
  refine hle.trans ?_
  have hinj : (univ.filter (fun x : ZMod p =>
      (fun γ : {γ // γ ∈ Λ} => (x * γ.1).val * 4 / p) = β)).card ≤
      ((Finset.univ : Finset (ZMod p)).filter
        (fun x => ∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))).card := by
    refine card_le_card_of_injOn (fun x => x - x₀) ?_ (fun x _ y _ h => sub_left_injective h)
    intro x hx
    have hx' := (mem_filter.mp hx).2
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    intro γ hγ
    have e1 := congr_fun hx' ⟨γ, hγ⟩
    have e2 := congr_fun hx₀' ⟨γ, hγ⟩
    simp only at e1 e2
    set a := (x * γ).val with ha
    set b := (x₀ * γ).val with hb
    have h : a * 4 / p = b * 4 / p := e1.trans e2.symm
    have h1 := Nat.mul_div_le (a * 4) p
    have h2 := Nat.lt_mul_div_succ (a * 4) hp
    have h3 := Nat.mul_div_le (b * 4) p
    have h4 := Nat.lt_mul_div_succ (b * 4) hp
    rw [h] at h1 h2
    rw [mul_add, mul_one] at h2 h4
    have hab : 4 * |((a : ℤ) - b)| ≤ p := by
      have h1' : ((p * (b * 4 / p) : ℕ) : ℤ) ≤ (a : ℤ) * 4 := by exact_mod_cast h1
      have h2' : (a : ℤ) * 4 < ((p * (b * 4 / p) : ℕ) : ℤ) + p := by exact_mod_cast h2
      have h3' : ((p * (b * 4 / p) : ℕ) : ℤ) ≤ (b : ℤ) * 4 := by exact_mod_cast h3
      have h4' : (b : ℤ) * 4 < ((p * (b * 4 / p) : ℕ) : ℤ) + p := by exact_mod_cast h4
      rcases abs_cases ((a : ℤ) - b) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    have ecast : (x - x₀) * γ = ((((a : ℤ) - b : ℤ)) : ZMod p) := by
      push_cast
      rw [ha, hb, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    rw [ecast]
    exact cos_nonneg_of_small _ hab
  exact_mod_cast hinj

end OMA.Dir

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R1.H3 := by
  intro p _ H hH
  obtain ⟨Λ, h1, h2⟩ := OMA.U2.bog H hH
  exact ⟨Λ, h1, h2, OMA.Dir.bohr_size Λ⟩
