import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.S17d

open MvPolynomial

variable {σ : Type*} (wt : σ → ℕ)

theorem mem_iff (n : ℕ) (p : MvPolynomial σ ℝ) :
    p ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ n} ↔
      ∀ d ∈ p.support, Finsupp.weight wt d ≤ n := by
  rw [mem_restrictSupport_iff]
  exact ⟨fun h d hd => h hd, fun h d hd => h d hd⟩

variable [DecidableEq σ]

theorem R_mono {a b : ℕ} (h : a ≤ b) {p : MvPolynomial σ ℝ}
    (hp : p ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ a}) :
    p ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ b} := by
  rw [mem_iff] at hp ⊢
  exact fun d hd => (hp d hd).trans h

theorem R_mul {a b : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : p ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ a})
    (hq : q ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ b}) :
    p * q ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ a + b} := by
  rw [mem_iff] at hp hq ⊢
  intro d hd
  obtain ⟨d1, h1, d2, h2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hd)
  rw [map_add]
  exact add_le_add (hp d1 h1) (hq d2 h2)

theorem R_C (c : ℝ) : (C c : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ 0} := by
  rw [mem_iff]
  intro d hd
  simp only [MvPolynomial.mem_support_iff, coeff_C] at hd
  have : d = 0 := by
    by_contra h
    exact hd (if_neg (Ne.symm h))
  simp [this]

theorem R_X (v : σ) : (X v : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ wt v} := by
  rw [mem_iff]
  intro d hd
  rw [MvPolynomial.support_X] at hd
  simp at hd
  simp [hd, Finsupp.weight_apply]

theorem R_pow {a : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ a}) (e : ℕ) :
    p ^ e ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ e * a} := by
  induction e with
  | zero => simpa using R_C wt 1
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact R_mul wt ih hp

theorem R_bind (f : σ → MvPolynomial σ ℝ)
    (hf : ∀ v, f v ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ wt v}) (n : ℕ)
    (p : MvPolynomial σ ℝ) (hp : p ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ n}) :
    bind₁ f p ∈ restrictSupport ℝ {d | Finsupp.weight wt d ≤ n} := by
  show aeval f p ∈ _
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hd' := (mem_iff wt n p).mp hp d hd
  rw [MvPolynomial.algebraMap_eq, C_mul']
  refine Submodule.smul_mem _ _ (R_mono wt hd' ?_)
  rw [Finsupp.weight_apply, Finsupp.sum]
  generalize d.support = s
  induction s using Finset.induction_on with
  | empty => simpa using R_C wt 1
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    exact R_mul wt (by simpa using R_pow wt (hf v) (d v)) ih

end OMA.S17d

open MvPolynomial OMA.S17d in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk patch r U V g hUV hp m
  obtain ⟨w, P, φ, L, hw, hw2, hP, hφ1, hφ2, hLip, hL, hg⟩ := hp
  refine ⟨w, fun i => bind₁ (Sum.elim (fun _ => X (Sum.inl ()) + C (m : ℝ)) (fun j => X (Sum.inr j)))
    (P i), φ, L, hw, hw2, fun i => ?_, hφ1, hφ2, hLip, hL.trans (Real.exp_le_exp.mpr hUV),
    fun t => ?_⟩
  · refine R_bind _ _ ?_ _ _ (hP i)
    rintro (u | j)
    · exact Submodule.add_mem _ (R_X _ _) (R_mono _ (by simp) (R_C _ _))
    · exact R_X _ _
  · show g (m + t) = _
    rw [hg]
    refine tsum_congr fun z => congrArg φ (funext fun i => ?_)
    rw [aeval_bind₁]
    congr 3
    funext v
    rcases v with u | j
    · simp [add_comm]
    · simp
