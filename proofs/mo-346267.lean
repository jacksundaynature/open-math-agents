import OMAStatements.S_mo_346267
import Mathlib

/-!
Proof of mo-346267: the minimal vectors of E7 and of E7* (rescaled), and of E6 and of E6*
(rescaled), are mutually the points of the sphere farthest from each other.

Idea: all four configurations are spherical 4-designs, so for a point `x` of the sphere the
inner products `t` with the configuration satisfy `sum t^4 = c^2 * sum t^2`, where `c` is the
inner product of a point of the other configuration with its nearest neighbours.  Hence
`sum t^2 (c^2 - t^2) = 0`: some `|t| >= c` (every point is within the claimed distance), and
equality forces every `t` into `{0, c, -c}`, which is an integrality condition that pins `x`
down as a point of the other configuration.
-/

open OMA.S_mo_346267

namespace H346267

lemma inner_eq (x y : E) : inner ℝ x y = ∑ k, x k * y k := by
  simp [PiLp.inner_apply, mul_comm]

lemma nsq (x : E) : ‖x‖ ^ 2 = ∑ k, x k ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

lemma dist_eq' (x y : E) : dist x y = Real.sqrt (∑ k, (x k - y k) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, sq_abs]

lemma dsq (x y : E) : ∑ k, (x k - y k) ^ 2 = ∑ k, x k ^ 2 + ∑ k, y k ^ 2 - 2 * ∑ k, x k * y k := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  ring_nf

lemma farthest_eq {S A B : Set E} (δ : ℝ) (hB : B.Nonempty) (hA : A.Nonempty)
    (h1 : ∀ y ∈ S, ∃ a ∈ A, ∑ k, (y k - a k) ^ 2 ≤ δ)
    (h2 : ∀ x ∈ B, x ∈ S ∧ ∀ a ∈ A, δ ≤ ∑ k, (x k - a k) ^ 2)
    (h3 : ∀ x ∈ S, (∀ a ∈ A, δ ≤ ∑ k, (x k - a k) ^ 2) → x ∈ B) : Farthest S A = B := by
  have lb : ∀ x ∈ B, Real.sqrt δ ≤ Metric.infDist x A := by
    intro x hx
    apply (Metric.isGLB_infDist hA).2
    rintro _ ⟨a, ha, rfl⟩
    show Real.sqrt δ ≤ dist x a
    rw [dist_eq']
    exact Real.sqrt_le_sqrt ((h2 x hx).2 a ha)
  ext x
  constructor
  · rintro ⟨hxS, hx⟩
    obtain ⟨b, hb⟩ := hB
    have h := hx b (h2 b hb).1
    apply h3 x hxS
    intro a ha
    have h' : Metric.infDist x A ≤ dist x a := Metric.infDist_le_dist_of_mem ha
    rw [dist_eq'] at h'
    have := (lb b hb).trans (h.trans h')
    exact (Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun k _ => sq_nonneg _)).1 this
  · intro hx
    refine ⟨(h2 x hx).1, fun y hy => ?_⟩
    obtain ⟨a, ha, hya⟩ := h1 y hy
    calc Metric.infDist y A ≤ dist y a := Metric.infDist_le_dist_of_mem ha
      _ ≤ Real.sqrt δ := by rw [dist_eq']; exact Real.sqrt_le_sqrt hya
      _ ≤ Metric.infDist x A := lb x hx

/-- nonnegative terms with zero sum are zero -/
lemma lzero (L : List ℝ) (g : ℝ → ℝ) (h : ∀ t ∈ L, 0 ≤ g t) (hs : (L.map g).sum = 0) :
    ∀ t ∈ L, g t = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons] at hs
    have ha := h a (by simp)
    have hL : 0 ≤ (L.map g).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; exact h t (by simp [ht]))
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · linarith
    · exact ih (fun t ht => h t (by simp [ht])) (by linarith) t ht

noncomputable def eA (i j : Fin 8) : Fin 8 → ℝ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
noncomputable def hr (S : Finset (Fin 8)) : Fin 8 → ℝ := fun k => if k ∈ S then 1/2 else -1/2
def vec (f : Fin 8 → ℝ) : E := WithLp.toLp 2 f
@[simp] lemma vec_apply (f : Fin 8 → ℝ) (k : Fin 8) : vec f k = f k := rfl

lemma sum_eA (v : Fin 8 → ℝ) (i j : Fin 8) : ∑ k, v k * eA i j k = v i - v j := by
  simp [eA, mul_sub, Finset.sum_sub_distrib]

lemma E7_neg {r : E} (h : r ∈ E7roots) : -r ∈ E7roots := by
  rcases h with ⟨i, j, hij, h⟩ | ⟨h, hs⟩
  · exact Or.inl ⟨j, i, hij.symm, fun k => by simp [h k]⟩
  · refine Or.inr ⟨fun k => by rcases h k with h | h <;> simp [h], ?_⟩
    simp [Finset.sum_neg_distrib, hs]

lemma E7_sum {r : E} (h : r ∈ E7roots) : ∑ k, r k = 0 := by
  rcases h with ⟨i, j, hij, h⟩ | ⟨h, hs⟩
  · simp [h, Finset.sum_sub_distrib]
  · exact hs

lemma E7_sq {r : E} (h : r ∈ E7roots) : ∑ k, r k ^ 2 = 2 := by
  rcases h with ⟨i, j, hij, h⟩ | ⟨h, hs⟩
  · simp only [h]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_eight] <;> norm_num
  · have : ∀ k, r k ^ 2 = 1/4 := fun k => by rcases h k with h | h <;> rw [h] <;> norm_num
    simp [this]; norm_num

def ZZ : AddSubgroup ℝ := (Int.castAddHom ℝ).range

lemma mem_ZZ {t : ℝ} : t ∈ ZZ ↔ ∃ n : ℤ, t = n := by
  simp only [ZZ, AddMonoidHom.mem_range, Int.coe_castAddHom]
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, hn.symm⟩

lemma int_mem (n : ℤ) : (n : ℝ) ∈ ZZ := mem_ZZ.2 ⟨n, rfl⟩

lemma sq_cases {u : ℝ} (h : u ^ 2 = 0 ∨ u ^ 2 = 1) : u ∈ ZZ := by
  rcases h with h | h
  · have : u = 0 := by nlinarith [sq_nonneg u]
    rw [this]; exact zero_mem _
  · have : (u - 1) * (u + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · have : u = ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [this]; exact int_mem 1
    · have : u = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      rw [this]; exact int_mem _

lemma int7root (v : Fin 8 → ℝ) (hs : ∑ k, v k = 0)
    (h01 : v 0 - v 1 ∈ ZZ) (h12 : v 1 - v 2 ∈ ZZ) (h23 : v 2 - v 3 ∈ ZZ) (h34 : v 3 - v 4 ∈ ZZ)
    (h45 : v 4 - v 5 ∈ ZZ) (h56 : v 5 - v 6 ∈ ZZ) (h67 : v 6 - v 7 ∈ ZZ)
    (hh : ∑ k, v k * hr {0,1,2,3} k ∈ ZZ) (r : E) (hr7 : r ∈ E7roots) :
    ∑ k, v k * r k ∈ ZZ := by
  have hz : ∀ k, v k - v 0 ∈ ZZ := by
    intro k
    fin_cases k
    · simp
    · have := neg_mem h01; convert this using 1; simp
    · have := neg_mem (add_mem h01 h12); convert this using 1; simp
    · have := neg_mem (add_mem (add_mem h01 h12) h23); convert this using 1; simp
    · have := neg_mem (add_mem (add_mem (add_mem h01 h12) h23) h34); convert this using 1; simp
    · have := neg_mem (add_mem (add_mem (add_mem (add_mem h01 h12) h23) h34) h45)
      convert this using 1; simp
    · have := neg_mem (add_mem (add_mem (add_mem (add_mem (add_mem h01 h12) h23) h34) h45) h56)
      convert this using 1; simp
    · have := neg_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem h01 h12) h23) h34) h45) h56) h67)
      convert this using 1; simp
  rcases hr7 with ⟨i, j, hij, h⟩ | ⟨h, hsum⟩
  · have e : ∑ k, v k * r k = (v i - v 0) - (v j - v 0) := by
      rw [show (fun k => v k * r k) = fun k => v k * eA i j k from funext fun k => by rw [h k]; rfl,
        sum_eA]; ring
    rw [e]; exact sub_mem (hz i) (hz j)
  · set s : Fin 8 → ℝ := fun k => if r k = 1/2 then 0 else 1 with hsdef
    have hrk : ∀ k, r k = 1/2 - s k := by
      intro k; rcases h k with h | h <;> simp [hsdef, h] <;> norm_num
    have hss : ∑ k, s k = 4 := by
      simp only [hrk, Finset.sum_sub_distrib] at hsum; simp at hsum; linarith
    have h4 : 4 * v 0 ∈ ZZ := by
      have e : 4 * v 0 = (∑ k, v k * hr {0,1,2,3} k) - (v 1 - v 0) - (v 2 - v 0) - (v 3 - v 0) := by
        simp [hr, Fin.sum_univ_eight]
        simp only [Fin.sum_univ_eight] at hs
        linarith
      rw [e]; exact sub_mem (sub_mem (sub_mem hh (hz 1)) (hz 2)) (hz 3)
    have hT : ∑ k, s k * (v k - v 0) ∈ ZZ := by
      apply AddSubgroup.sum_mem
      intro k _
      by_cases hk : r k = 1/2
      · simp [hsdef, hk]
      · have : r k ≠ 2⁻¹ := by norm_num at hk ⊢; exact hk
        simp [hsdef, this, hz k]
    have e : ∑ k, v k * r k = -(∑ k, s k * (v k - v 0)) - 4 * v 0 := by
      simp only [hrk]
      simp only [Fin.sum_univ_eight] at hs hss ⊢
      linear_combination (1/2) * hs - (v 0) * hss
    rw [e]; exact sub_mem (neg_mem hT) h4

lemma two_supp (w : Fin 8 → ℤ) (hs : ∑ k, w k = 0) (hq : ∑ k, w k ^ 2 = 2) :
    ∃ i j, i ≠ j ∧ ∀ k, w k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  have hb : ∀ k, w k ^ 2 ≤ 2 := fun k => by
    rw [← hq]; exact Finset.single_le_sum (f := fun k => w k ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  have hb' : ∀ k, -1 ≤ w k ∧ w k ≤ 1 := fun k => by
    have := hb k; constructor <;> nlinarith
  have hz : ∀ k, w k ≠ 0 → w k ^ 2 = 1 := fun k hk => by
    rcases hb' k with ⟨a, b⟩
    have : w k = 1 ∨ w k = -1 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  obtain ⟨i, hi⟩ : ∃ i, w i = 1 := by
    by_contra hne; push Not at hne
    have hle : ∀ k ∈ Finset.univ, w k ≤ 0 := fun k _ => by have := hb' k; have := hne k; omega
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hs
    simp [h0] at hq
  obtain ⟨j, hj⟩ : ∃ j, w j = -1 := by
    by_contra hne; push Not at hne
    have hle : ∀ k ∈ Finset.univ, 0 ≤ w k := fun k _ => by have := hb' k; have := hne k; omega
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hle).1 hs
    simp [h0] at hq
  have hij : i ≠ j := by rintro rfl; omega
  refine ⟨i, j, hij, fun k => ?_⟩
  by_cases hki : k = i
  · subst hki; simp [hi, hij]
  by_cases hkj : k = j
  · subst hkj; simp [hj, hki]
  simp only [hki, hkj, if_false, sub_zero]
  have hsub : ({i, j, k} : Finset (Fin 8)) ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun k => w k ^ 2) (fun _ _ _ => sq_nonneg _)
  rw [hq, Finset.sum_insert (by simp [hij, Ne.symm hki]), Finset.sum_insert (by simp [Ne.symm hkj]),
    Finset.sum_singleton, hi, hj] at this
  nlinarith [sq_nonneg (w k)]

lemma int7 (x : Fin 8 → ℝ) (hs : ∑ k, x k = 0) (hq : ∑ k, x k ^ 2 = 2)
    (h01 : x 0 + x 1 ∈ ZZ) (h02 : x 0 + x 2 ∈ ZZ) (h03 : x 0 + x 3 ∈ ZZ) (h04 : x 0 + x 4 ∈ ZZ)
    (h05 : x 0 + x 5 ∈ ZZ) (h06 : x 0 + x 6 ∈ ZZ) (h07 : x 0 + x 7 ∈ ZZ) (h12 : x 1 + x 2 ∈ ZZ) :
    vec x ∈ E7roots := by
  obtain ⟨M, hM⟩ := mem_ZZ.1 (show 2 * x 0 ∈ ZZ by
    have := sub_mem (add_mem h01 h02) h12; convert this using 1; ring)
  obtain ⟨n1, e1⟩ := mem_ZZ.1 h01
  obtain ⟨n2, e2⟩ := mem_ZZ.1 h02
  obtain ⟨n3, e3⟩ := mem_ZZ.1 h03
  obtain ⟨n4, e4⟩ := mem_ZZ.1 h04
  obtain ⟨n5, e5⟩ := mem_ZZ.1 h05
  obtain ⟨n6, e6⟩ := mem_ZZ.1 h06
  obtain ⟨n7, e7⟩ := mem_ZZ.1 h07
  set z : Fin 8 → ℤ := ![M, 2*n1 - M, 2*n2 - M, 2*n3 - M, 2*n4 - M, 2*n5 - M, 2*n6 - M, 2*n7 - M] with hzdef
  have hz : ∀ k, 2 * x k = z k := by
    intro k; fin_cases k <;> simp [hzdef] <;> push_cast <;> linarith
  have hpar : ∀ k, ∃ t : ℤ, z k = M + 2 * t := by
    intro k; fin_cases k
    · exact ⟨0, by simp [hzdef]⟩
    all_goals exact ⟨_ - M, by simp [hzdef]; ring⟩
  have hsz : ∑ k, (z k : ℝ) ^ 2 = 8 := by
    simp only [← hz]; simp only [mul_pow, ← Finset.mul_sum, hq]; norm_num
  rcases Int.even_or_odd M with ⟨K, hK⟩ | ⟨K, hK⟩
  · -- integer case
    have hw : ∀ k, ∃ t : ℤ, x k = t := by
      intro k; obtain ⟨t, ht⟩ := hpar k
      refine ⟨K + t, ?_⟩
      have := hz k; rw [ht, hK] at this; push_cast at this ⊢; linarith
    choose w hw using hw
    have hs' : ∑ k, w k = 0 := by
      have : ((∑ k, w k : ℤ) : ℝ) = 0 := by push_cast; simp only [← hw]; exact hs
      exact_mod_cast this
    have hq' : ∑ k, w k ^ 2 = 2 := by
      have : ((∑ k, w k ^ 2 : ℤ) : ℝ) = 2 := by push_cast; simp only [← hw]; exact hq
      exact_mod_cast this
    obtain ⟨i, j, hij, hk⟩ := two_supp w hs' hq'
    exact Or.inl ⟨i, j, hij, fun k => by rw [vec_apply, hw k, hk k]; push_cast; split_ifs <;> simp⟩
  · -- half-integer case
    have hodd : ∀ k, 1 ≤ (z k : ℝ) ^ 2 := by
      intro k; obtain ⟨t, ht⟩ := hpar k
      have : z k = 2 * (K + t) + 1 := by rw [ht, hK]; ring
      have h1 : (1 : ℤ) ≤ z k ^ 2 := by
        rw [this]; rcases le_or_gt 0 (K + t) with h | h <;> nlinarith
      exact_mod_cast h1
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin 8)), (z k : ℝ) ^ 2 - 1 = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by linarith [hodd k])).1
      rw [Finset.sum_sub_distrib, hsz]; simp
    refine Or.inr ⟨fun k => ?_, by simpa using hs⟩
    have h1 := hzero k (Finset.mem_univ _)
    rw [← hz k] at h1
    have : (x k - 1/2) * (x k + 1/2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; simp; linarith
    · right; simp; linarith
def P7 : List (Fin 8 × Fin 8) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,0), (2,1), (2,3), (2,4), (2,5), (2,6), (2,7), (3,0), (3,1), (3,2), (3,4), (3,5), (3,6), (3,7), (4,0), (4,1), (4,2), (4,3), (4,5), (4,6), (4,7), (5,0), (5,1), (5,2), (5,3), (5,4), (5,6), (5,7), (6,0), (6,1), (6,2), (6,3), (6,4), (6,5), (6,7), (7,0), (7,1), (7,2), (7,3), (7,4), (7,5), (7,6)]
def S7 : List (Finset (Fin 8)) := [{0,1,2,3}, {0,1,2,4}, {0,1,2,5}, {0,1,2,6}, {0,1,2,7}, {0,1,3,4}, {0,1,3,5}, {0,1,3,6}, {0,1,3,7}, {0,1,4,5}, {0,1,4,6}, {0,1,4,7}, {0,1,5,6}, {0,1,5,7}, {0,1,6,7}, {0,2,3,4}, {0,2,3,5}, {0,2,3,6}, {0,2,3,7}, {0,2,4,5}, {0,2,4,6}, {0,2,4,7}, {0,2,5,6}, {0,2,5,7}, {0,2,6,7}, {0,3,4,5}, {0,3,4,6}, {0,3,4,7}, {0,3,5,6}, {0,3,5,7}, {0,3,6,7}, {0,4,5,6}, {0,4,5,7}, {0,4,6,7}, {0,5,6,7}, {1,2,3,4}, {1,2,3,5}, {1,2,3,6}, {1,2,3,7}, {1,2,4,5}, {1,2,4,6}, {1,2,4,7}, {1,2,5,6}, {1,2,5,7}, {1,2,6,7}, {1,3,4,5}, {1,3,4,6}, {1,3,4,7}, {1,3,5,6}, {1,3,5,7}, {1,3,6,7}, {1,4,5,6}, {1,4,5,7}, {1,4,6,7}, {1,5,6,7}, {2,3,4,5}, {2,3,4,6}, {2,3,4,7}, {2,3,5,6}, {2,3,5,7}, {2,3,6,7}, {2,4,5,6}, {2,4,5,7}, {2,4,6,7}, {2,5,6,7}, {3,4,5,6}, {3,4,5,7}, {3,4,6,7}, {3,5,6,7}, {4,5,6,7}]
def P28 : List (Fin 8 × Fin 8) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)]
def P6 : List (Fin 8 × Fin 8) := [(0,1), (1,0), (2,3), (2,4), (2,5), (2,6), (2,7), (3,2), (3,4), (3,5), (3,6), (3,7), (4,2), (4,3), (4,5), (4,6), (4,7), (5,2), (5,3), (5,4), (5,6), (5,7), (6,2), (6,3), (6,4), (6,5), (6,7), (7,2), (7,3), (7,4), (7,5), (7,6)]
def S6 : List (Finset (Fin 8)) := [{0,2,3,4}, {0,2,3,5}, {0,2,3,6}, {0,2,3,7}, {0,2,4,5}, {0,2,4,6}, {0,2,4,7}, {0,2,5,6}, {0,2,5,7}, {0,2,6,7}, {0,3,4,5}, {0,3,4,6}, {0,3,4,7}, {0,3,5,6}, {0,3,5,7}, {0,3,6,7}, {0,4,5,6}, {0,4,5,7}, {0,4,6,7}, {0,5,6,7}, {1,2,3,4}, {1,2,3,5}, {1,2,3,6}, {1,2,3,7}, {1,2,4,5}, {1,2,4,6}, {1,2,4,7}, {1,2,5,6}, {1,2,5,7}, {1,2,6,7}, {1,3,4,5}, {1,3,4,6}, {1,3,4,7}, {1,3,5,6}, {1,3,5,7}, {1,3,6,7}, {1,4,5,6}, {1,4,5,7}, {1,4,6,7}, {1,5,6,7}]
def P15 : List (Fin 8 × Fin 8) := [(2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)]
def A6 : List (Fin 8) := [2, 3, 4, 5, 6, 7]

noncomputable def vd (i j : Fin 8) : Fin 8 → ℝ :=
  fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0) - 1/4

noncomputable def R7 : List (Fin 8 → ℝ) := P7.map (fun p => eA p.1 p.2) ++ S7.map hr
noncomputable def D28 : List (Fin 8 → ℝ) := P28.map (fun p => vd p.1 p.2)

set_option maxHeartbeats 4000000 in
lemma momR7 (y : Fin 8 → ℝ) (h : ∑ k, y k = 0) :
    (R7.map (fun f => (∑ k, y k * f k) ^ 2)).sum = 36 * ∑ k, y k ^ 2 ∧
    (R7.map (fun f => (∑ k, y k * f k) ^ 2 * (4/3 - (∑ k, y k * f k) ^ 2))).sum =
      48 * (∑ k, y k ^ 2) - 24 * (∑ k, y k ^ 2) ^ 2 := by
  simp only [Fin.sum_univ_eight] at h ⊢
  have h7 : y 7 = -(y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6) := by linarith
  simp only [R7, P7, S7, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, eA, hr]
  simp
  rw [h7]
  constructor <;> ring

set_option maxHeartbeats 4000000 in
lemma momD28 (y : Fin 8 → ℝ) (h : ∑ k, y k = 0) :
    (D28.map (fun f => (∑ k, y k * f k) ^ 2)).sum = 6 * ∑ k, y k ^ 2 ∧
    (D28.map (fun f => (∑ k, y k * f k) ^ 2 * (1 - (∑ k, y k * f k) ^ 2))).sum =
      6 * (∑ k, y k ^ 2) - 3 * (∑ k, y k ^ 2) ^ 2 := by
  simp only [Fin.sum_univ_eight] at h ⊢
  have h7 : y 7 = -(y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6) := by linarith
  simp only [D28, P28, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vd]
  simp
  rw [h7]
  constructor <;> ring

lemma R7_mem : ∀ f ∈ R7, vec f ∈ E7roots := by
  intro f hf
  simp only [R7, List.mem_append, List.mem_map] at hf
  rcases hf with ⟨p, hp, rfl⟩ | ⟨S, hS, rfl⟩
  · have : p.1 ≠ p.2 := by revert p; decide
    exact Or.inl ⟨p.1, p.2, this, fun k => rfl⟩
  · refine Or.inr ⟨fun k => ?_, ?_⟩
    · simp only [vec_apply, hr]; split_ifs <;> norm_num
    · revert S; simp only [S7, List.mem_cons, List.mem_nil_iff, or_false]
      intro S hS
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [vec_apply, hr, Fin.sum_univ_eight] <;> norm_num

lemma sum_vd (r : Fin 8 → ℝ) (i j : Fin 8) :
    ∑ k, r k * vd i j k = r i + r j - (1/4) * ∑ k, r k := by
  simp [vd, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

lemma E7_pair {r : E} (h : r ∈ E7roots) (i j : Fin 8) (hij : i ≠ j) : r i + r j ∈ ZZ := by
  rcases h with ⟨a, b, hab, h⟩ | ⟨h, hs⟩
  · have hk : ∀ k, r k ∈ ZZ := fun k => by
      rw [h k]
      have h1 : (1:ℝ) ∈ ZZ := by simpa using int_mem 1
      split_ifs <;> simp [h1]
    exact add_mem (hk i) (hk j)
  · rcases h i with hi | hi <;> rcases h j with hj | hj <;> rw [hi, hj]
    · have : (1/2 : ℝ) + 1/2 = ((1:ℤ):ℝ) := by norm_num
      rw [this]; exact int_mem 1
    · simp
    · simp
    · have : -(1/2 : ℝ) + -(1/2) = ((-1:ℤ):ℝ) := by norm_num
      rw [this]; exact int_mem _

lemma D28_mem : ∀ f ∈ D28, vec f ∈ E7dualMin := by
  intro f hf
  simp only [D28, List.mem_map] at hf
  obtain ⟨p, hp, rfl⟩ := hf
  have hne : p.1 ≠ p.2 := by revert p; decide
  have hsn : ∑ k, vd p.1 p.2 k = 0 ∧ ∑ k, vd p.1 p.2 k ^ 2 = 3/2 := by
    revert p; simp only [P28, List.mem_cons, List.mem_nil_iff, or_false]
    intro p hp _
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [vd, Fin.sum_univ_eight] <;> norm_num
  refine ⟨by simpa using hsn.1, by rw [nsq]; simpa using hsn.2, fun r hr => ?_⟩
  rw [inner_eq]
  simp only [vec_apply]
  have e : ∑ k, vd p.1 p.2 k * r k = r p.1 + r p.2 := by
    rw [show (fun k => vd p.1 p.2 k * r k) = fun k => r k * vd p.1 p.2 k from funext fun k => mul_comm _ _,
      sum_vd, E7_sum hr]; ring
  rw [e]
  obtain ⟨n, hn⟩ := mem_ZZ.1 (E7_pair hr p.1 p.2 hne)
  exact ⟨n, hn⟩

lemma list_le (L : List (Fin 8 → ℝ)) (y : Fin 8 → ℝ) (C : ℝ)
    (hle : ∀ f ∈ L, (∑ k, y k * f k) ^ 2 ≤ C)
    (hmom : (L.map (fun f => (∑ k, y k * f k) ^ 2 * (C - (∑ k, y k * f k) ^ 2))).sum = 0) :
    ∀ f ∈ L, (∑ k, y k * f k) ^ 2 = 0 ∨ (∑ k, y k * f k) ^ 2 = C := by
  have h := lzero (L.map (fun f => ∑ k, y k * f k)) (fun s => s ^ 2 * (C - s ^ 2))
    (by intro s hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs
        exact mul_nonneg (sq_nonneg _) (by linarith [hle f hf]))
    (by rw [List.map_map]; exact hmom)
  intro f hf
  have := h _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  rcases mul_eq_zero.1 this with h1 | h1
  · left; exact h1
  · right; linarith

lemma list_lt (L : List (Fin 8 → ℝ)) (y : Fin 8 → ℝ) (C : ℝ)
    (hlt : ∀ f ∈ L, (∑ k, y k * f k) ^ 2 < C)
    (hmom : (L.map (fun f => (∑ k, y k * f k) ^ 2 * (C - (∑ k, y k * f k) ^ 2))).sum = 0)
    (hpos : 0 < (L.map (fun f => (∑ k, y k * f k) ^ 2)).sum) : False := by
  have h := list_le L y C (fun f hf => (hlt f hf).le) hmom
  have : (L.map (fun f => (∑ k, y k * f k) ^ 2)).sum = 0 := by
    apply List.sum_eq_zero
    intro s hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs
    rcases h f hf with h1 | h1
    · exact h1
    · exact absurd h1 (ne_of_lt (hlt f hf))
  linarith

lemma sph7 {y : E} (h : y ∈ sphere7) : ∑ k, y k = 0 ∧ ∑ k, y k ^ 2 = 2 := by
  obtain ⟨h1, h2⟩ := h; exact ⟨h1, by rw [← nsq]; exact h2⟩

lemma dual7_le {v r : E} (hv : v ∈ E7dualMin) (hr : r ∈ E7roots) : ∑ k, v k * r k ≤ 1 := by
  obtain ⟨_, hvn, hvi⟩ := hv
  obtain ⟨n, hn⟩ := hvi r hr
  have cs := real_inner_mul_inner_self_le v r
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hvn, nsq r, E7_sq hr, hn] at cs
  rw [← inner_eq, hn]
  by_contra hc; push Not at hc
  have : (2 : ℤ) ≤ n := by
    by_contra h2; push Not at h2; have : n ≤ 1 := by omega
    have : (n : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  have : (2 : ℝ) ≤ n := by exact_mod_cast this
  nlinarith

lemma dual7_neg {v : E} (hv : v ∈ E7dualMin) : -v ∈ E7dualMin := by
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨by simp [Finset.sum_neg_distrib, h1], by rw [norm_neg]; exact h2, fun r hr => ?_⟩
  obtain ⟨n, hn⟩ := h3 r hr
  exact ⟨-n, by rw [inner_neg_left, hn]; push_cast; ring⟩

noncomputable def c1 : ℝ := Real.sqrt (4/3)
lemma c1_pos : 0 < c1 := Real.sqrt_pos.2 (by norm_num)
lemma c1_sq : c1 ^ 2 = 4/3 := Real.sq_sqrt (by norm_num)

lemma D_smul (y v : E) (c : ℝ) :
    ∑ k, (y k - (c • v) k) ^ 2 = ∑ k, y k ^ 2 + c ^ 2 * ∑ k, v k ^ 2 - 2 * c * ∑ k, y k * v k := by
  rw [dsq]; simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  simp only [mul_left_comm _ c, ← Finset.mul_sum]; ring

lemma D_root (y r : E) (hy : ∑ k, y k ^ 2 = 2) (hr : ∑ k, r k ^ 2 = 2) :
    ∑ k, (y k - r k) ^ 2 = 4 - 2 * ∑ k, y k * r k := by
  rw [dsq, hy, hr]; ring

theorem case1 : Farthest sphere7 E7roots = scaled (Real.sqrt (4 / 3)) E7dualMin := by
  have hd01 : vec (vd 0 1) ∈ E7dualMin := D28_mem _ (by simp [D28, P28])
  refine farthest_eq (4 - 2 * c1) ?_ ?_ ?_ ?_ ?_
  · exact ⟨Real.sqrt (4/3) • vec (vd 0 1), ⟨vec (vd 0 1), hd01, rfl⟩⟩
  · exact ⟨vec (eA 0 1), R7_mem (eA 0 1) (by simp [R7, P7])⟩
  · -- every point of the sphere is close to a root
    intro y hy
    obtain ⟨hys, hyq⟩ := sph7 hy
    by_contra hcon; push Not at hcon
    have hlt : ∀ f ∈ R7, (∑ k, y k * f k) ^ 2 < 4/3 := by
      intro f hf
      have h1 := hcon _ (R7_mem f hf)
      have h2 := hcon _ (E7_neg (R7_mem f hf))
      rw [D_root y _ hyq (E7_sq (R7_mem f hf))] at h1
      rw [D_root y _ hyq (E7_sq (E7_neg (R7_mem f hf)))] at h2
      simp only [vec_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 h2
      rw [← c1_sq]; nlinarith [c1_pos]
    obtain ⟨m1, m2⟩ := momR7 (fun k => y k) hys
    rw [hyq] at m1 m2
    exact list_lt R7 (fun k => y k) (4/3) hlt (by rw [m2]; norm_num) (by rw [m1]; norm_num)
  · rintro _ ⟨v, hv, rfl⟩
    have hvs := hv.1
    have hvq : ∑ k, v k ^ 2 = 3/2 := by rw [← nsq]; exact hv.2.1
    refine ⟨⟨?_, ?_⟩, fun a ha => ?_⟩
    · simp [← Finset.mul_sum, hvs]
    · rw [nsq]; simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hvq]
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    · rw [dsq]
      have e1 : ∑ k, ((Real.sqrt (4/3)) • v) k ^ 2 = 2 := by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hvq]
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      have e2 : ∑ k, ((Real.sqrt (4/3)) • v) k * a k = c1 * ∑ k, v k * a k := by
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, c1]; ring_nf
      rw [e1, E7_sq ha, e2]
      have := dual7_le hv ha
      nlinarith [c1_pos]
  · intro x hx hall
    obtain ⟨hxs, hxq⟩ := sph7 hx
    have hle : ∀ f ∈ R7, (∑ k, x k * f k) ^ 2 ≤ 4/3 := by
      intro f hf
      have h1 := hall _ (R7_mem f hf)
      have h2 := hall _ (E7_neg (R7_mem f hf))
      rw [D_root x _ hxq (E7_sq (R7_mem f hf))] at h1
      rw [D_root x _ hxq (E7_sq (E7_neg (R7_mem f hf)))] at h2
      simp only [vec_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 h2
      rw [← c1_sq]; nlinarith [c1_pos]
    obtain ⟨m1, m2⟩ := momR7 (fun k => x k) hxs
    rw [hxq] at m2
    have hc := list_le R7 (fun k => x k) (4/3) hle (by rw [m2]; norm_num)
    set w : Fin 8 → ℝ := fun k => c1⁻¹ * x k with hw
    have hci : c1⁻¹ ^ 2 = 3/4 := by rw [inv_pow, c1_sq]; norm_num
    have hwf : ∀ f ∈ R7, ∑ k, w k * f k ∈ ZZ := by
      intro f hf
      apply sq_cases
      have e : ∑ k, w k * f k = c1⁻¹ * ∑ k, x k * f k := by
        simp only [hw, Finset.mul_sum]; ring_nf
      rw [e, mul_pow, hci]
      rcases hc f hf with h | h <;> rw [h] <;> norm_num
    have hpair : ∀ i j : Fin 8, (i, j) ∈ P7 → w i - w j ∈ ZZ := by
      intro i j hij
      have := hwf (eA i j) (List.mem_append_left _ (List.mem_map.2 ⟨(i, j), hij, rfl⟩))
      rwa [sum_eA] at this
    have hws : ∑ k, w k = 0 := by simp [hw, ← Finset.mul_sum, hxs]
    have hint := int7root w hws (hpair 0 1 (by decide)) (hpair 1 2 (by decide)) (hpair 2 3 (by decide))
      (hpair 3 4 (by decide)) (hpair 4 5 (by decide)) (hpair 5 6 (by decide)) (hpair 6 7 (by decide))
      (hwf _ (List.mem_append_right _ (List.mem_map.2 ⟨{0,1,2,3}, by decide, rfl⟩)))
    refine ⟨c1⁻¹ • x, ⟨?_, ?_, fun r hr => ?_⟩, ?_⟩
    · simp [← Finset.mul_sum, hxs]
    · rw [nsq]; simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hxq, hci]
      norm_num
    · obtain ⟨n, hn⟩ := mem_ZZ.1 (hint r hr)
      exact ⟨n, by rw [inner_eq]; simpa [hw] using hn⟩
    · show Real.sqrt (4/3) • (c1⁻¹ • x) = x
      rw [smul_smul, show Real.sqrt (4/3) = c1 from rfl, mul_inv_cancel₀ c1_pos.ne', one_smul]

lemma D_dual (y v : E) (hy : ∑ k, y k ^ 2 = 2) (hv : ∑ k, v k ^ 2 = 3/2) :
    ∑ k, (y k - (Real.sqrt (4/3) • v) k) ^ 2 = 4 - 2 * c1 * ∑ k, y k * v k := by
  rw [D_smul, hy, hv, show Real.sqrt (4/3) = c1 from rfl, c1_sq]; ring

lemma sumvd_eq (y : Fin 8 → ℝ) (hy : ∑ k, y k = 0) (i j : Fin 8) :
    ∑ k, y k * vd i j k = y i + y j := by rw [sum_vd, hy]; ring

theorem case2 : Farthest sphere7 (scaled (Real.sqrt (4 / 3)) E7dualMin) = E7roots := by
  have hd01 : vec (vd 0 1) ∈ E7dualMin := D28_mem _ (by simp [D28, P28])
  have dq : ∀ {v : E}, v ∈ E7dualMin → ∑ k, v k ^ 2 = 3/2 := fun hv => by rw [← nsq]; exact hv.2.1
  refine farthest_eq (4 - 2 * c1) ?_ ?_ ?_ ?_ ?_
  · exact ⟨vec (eA 0 1), R7_mem (eA 0 1) (by simp [R7, P7])⟩
  · exact ⟨Real.sqrt (4/3) • vec (vd 0 1), ⟨vec (vd 0 1), hd01, rfl⟩⟩
  · intro y hy
    obtain ⟨hys, hyq⟩ := sph7 hy
    by_contra hcon; push Not at hcon
    have hlt : ∀ f ∈ D28, (∑ k, y k * f k) ^ 2 < 1 := by
      intro f hf
      have hm := D28_mem f hf
      have h1 := hcon _ ⟨_, hm, rfl⟩
      have h2 := hcon _ ⟨_, dual7_neg hm, rfl⟩
      simp only at h1 h2
      rw [D_dual y _ hyq (dq hm)] at h1
      rw [D_dual y _ hyq (dq (dual7_neg hm))] at h2
      simp only [vec_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 h2
      have := c1_pos
      have a1 : ∑ k, y k * f k < 1 := by nlinarith
      have a2 : -(∑ k, y k * f k) < 1 := by nlinarith
      nlinarith
    obtain ⟨m1, m2⟩ := momD28 (fun k => y k) hys
    rw [hyq] at m1 m2
    exact list_lt D28 (fun k => y k) 1 hlt (by rw [m2]; norm_num) (by rw [m1]; norm_num)
  · intro r hr
    refine ⟨⟨E7_sum hr, by rw [nsq]; exact E7_sq hr⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    simp only
    rw [D_dual r v (E7_sq hr) (dq hv)]
    have := dual7_le hv hr
    have e : ∑ k, r k * v k = ∑ k, v k * r k := Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [e]; nlinarith [c1_pos]
  · intro x hx hall
    obtain ⟨hxs, hxq⟩ := sph7 hx
    have hle : ∀ f ∈ D28, (∑ k, x k * f k) ^ 2 ≤ 1 := by
      intro f hf
      have hm := D28_mem f hf
      have h1 := hall _ ⟨_, hm, rfl⟩
      have h2 := hall _ ⟨_, dual7_neg hm, rfl⟩
      simp only at h1 h2
      rw [D_dual x _ hxq (dq hm)] at h1
      rw [D_dual x _ hxq (dq (dual7_neg hm))] at h2
      simp only [vec_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 h2
      have := c1_pos
      have a1 : ∑ k, x k * f k ≤ 1 := by nlinarith
      have a2 : -(∑ k, x k * f k) ≤ 1 := by nlinarith
      nlinarith
    obtain ⟨m1, m2⟩ := momD28 (fun k => x k) hxs
    rw [hxq] at m2
    have hc := list_le D28 (fun k => x k) 1 hle (by rw [m2]; norm_num)
    have hp : ∀ i j : Fin 8, (i, j) ∈ P28 → x i + x j ∈ ZZ := by
      intro i j hij
      have := hc (vd i j) (List.mem_map.2 ⟨(i, j), hij, rfl⟩)
      have e := sumvd_eq (fun k => x k) hxs i j
      simp only at e
      rw [e] at this
      exact sq_cases this
    have := int7 (fun k => x k) hxs hxq (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
      (hp 0 4 (by decide)) (hp 0 5 (by decide)) (hp 0 6 (by decide)) (hp 0 7 (by decide))
      (hp 1 2 (by decide))
    exact this

noncomputable def dA (a b : Fin 8) : Fin 8 → ℝ :=
  fun k => if k = 0 ∨ k = 1 then 0 else if k = a ∨ k = b then -2/3 else 1/3
noncomputable def dB (a : Fin 8) : Fin 8 → ℝ :=
  fun k => if k = 0 then -1/2 else if k = 1 then 1/2 else if k = a then 5/6 else -1/6
noncomputable def dC (a : Fin 8) : Fin 8 → ℝ :=
  fun k => if k = 0 then -1/2 else if k = 1 then 1/2 else if k = a then -5/6 else 1/6

noncomputable def R6 : List (Fin 8 → ℝ) := P6.map (fun p => eA p.1 p.2) ++ S6.map hr
noncomputable def D27 : List (Fin 8 → ℝ) :=
  P15.map (fun p => dA p.1 p.2) ++ A6.map dB ++ A6.map dC

set_option maxHeartbeats 4000000 in
lemma momR6 (y : Fin 8 → ℝ) (h : ∑ k, y k = 0) (h01 : y 0 + y 1 = 0) :
    (R6.map (fun f => (∑ k, y k * f k) ^ 2)).sum = 24 * ∑ k, y k ^ 2 ∧
    (R6.map (fun f => (∑ k, y k * f k) ^ 2 * (3/2 - (∑ k, y k * f k) ^ 2))).sum =
      36 * (∑ k, y k ^ 2) - 18 * (∑ k, y k ^ 2) ^ 2 := by
  simp only [Fin.sum_univ_eight] at h ⊢
  have h1 : y 1 = -y 0 := by linarith
  have h7 : y 7 = -(y 2 + y 3 + y 4 + y 5 + y 6) := by linarith
  simp only [R6, P6, S6, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, eA, hr]
  simp
  rw [h1, h7]
  constructor <;> ring

set_option maxHeartbeats 4000000 in
lemma momD27 (y : Fin 8 → ℝ) (h : ∑ k, y k = 0) (h01 : y 0 + y 1 = 0) :
    (D27.map (fun f => (∑ k, y k * f k) ^ 2)).sum = 6 * ∑ k, y k ^ 2 ∧
    (D27.map (fun f => (∑ k, y k * f k) ^ 2 * (1 - (∑ k, y k * f k) ^ 2))).sum =
      6 * (∑ k, y k ^ 2) - 3 * (∑ k, y k ^ 2) ^ 2 := by
  simp only [Fin.sum_univ_eight] at h ⊢
  have h1 : y 1 = -y 0 := by linarith
  have h7 : y 7 = -(y 2 + y 3 + y 4 + y 5 + y 6) := by linarith
  simp only [D27, P15, A6, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, dA, dB, dC]
  simp
  rw [h1, h7]
  constructor <;> ring

lemma int6root (v : Fin 8 → ℝ) (hs : ∑ k, v k = 0) (h01s : v 0 + v 1 = 0)
    (d01 : v 0 - v 1 ∈ ZZ) (d23 : v 2 - v 3 ∈ ZZ) (d34 : v 3 - v 4 ∈ ZZ)
    (d45 : v 4 - v 5 ∈ ZZ) (d56 : v 5 - v 6 ∈ ZZ) (d67 : v 6 - v 7 ∈ ZZ)
    (hh : ∑ k, v k * hr {0,2,3,4} k ∈ ZZ) (r : E) (hr6 : r ∈ E6roots) :
    ∑ k, v k * r k ∈ ZZ := by
  have hz : ∀ k : Fin 8, 2 ≤ k.val → v k - v 2 ∈ ZZ := by
    intro k hk
    fin_cases k
    · simp at hk
    · simp at hk
    · simp
    · have := neg_mem d23; convert this using 1; simp
    · have := neg_mem (add_mem d23 d34); convert this using 1; simp
    · have := neg_mem (add_mem (add_mem d23 d34) d45); convert this using 1; simp
    · have := neg_mem (add_mem (add_mem (add_mem d23 d34) d45) d56); convert this using 1; simp
    · have := neg_mem (add_mem (add_mem (add_mem (add_mem d23 d34) d45) d56) d67)
      convert this using 1; simp
  have hpair : ∀ a b : Fin 8, 2 ≤ a.val → 2 ≤ b.val → v a - v b ∈ ZZ := by
    intro a b ha hb
    have := sub_mem (hz a ha) (hz b hb); convert this using 1; ring
  obtain ⟨hr7, hc⟩ := hr6
  rcases hr7 with ⟨i, j, hij, h⟩ | ⟨h, hsum⟩
  · have e : ∑ k, v k * r k = v i - v j := by
      rw [show (fun k => v k * r k) = fun k => v k * eA i j k from funext fun k => by rw [h k]; rfl,
        sum_eA]
    rw [e]
    rw [h 0, h 1] at hc
    fin_cases i <;> fin_cases j <;> simp at hc hij ⊢
    all_goals first
      | exact d01
      | (simpa using neg_mem d01)
      | exact hpair _ _ (by decide) (by decide)
  · set s : Fin 8 → ℝ := fun k => if r k = 1/2 then 0 else 1 with hsdef
    have hrk : ∀ k, r k = 1/2 - s k := by
      intro k; rcases h k with h | h <;> simp [hsdef, h] <;> norm_num
    have hs01 : (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 1 = 0) := by
      rcases h 0 with h0 | h0
      · left; have : r 1 = -(1/2) := by linarith
        constructor
        · simp [hsdef, h0]
        · simp [hsdef, this]; norm_num
      · right; have : r 1 = 1/2 := by linarith
        constructor
        · simp [hsdef, h0]; norm_num
        · simp [hsdef, this]
    have hss : s 2 + s 3 + s 4 + s 5 + s 6 + s 7 = 3 := by
      simp only [Fin.sum_univ_eight, hrk] at hsum
      rcases hs01 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hsum <;> linarith
    have tm : ∀ k : Fin 8, 2 ≤ k.val → s k * (v k - v 2) ∈ ZZ := by
      intro k hk
      by_cases hk' : r k = 1/2
      · simp [hsdef, hk']
      · have : r k ≠ 2⁻¹ := by norm_num at hk' ⊢; exact hk'
        simp [hsdef, this, hz k hk]
    have hT : s 3 * (v 3 - v 2) + s 4 * (v 4 - v 2) + s 5 * (v 5 - v 2) + s 6 * (v 6 - v 2)
        + s 7 * (v 7 - v 2) ∈ ZZ :=
      add_mem (add_mem (add_mem (add_mem (tm 3 (by decide)) (tm 4 (by decide))) (tm 5 (by decide)))
        (tm 6 (by decide))) (tm 7 (by decide))
    have hs' := hs
    simp only [Fin.sum_univ_eight] at hs'
    have hp : v 0 + 3 * v 2 ∈ ZZ := by
      have e : v 0 + 3 * v 2 = (∑ k, v k * hr {0,2,3,4} k) - (v 3 - v 2) - (v 4 - v 2) := by
        simp [hr, Fin.sum_univ_eight]
        linarith
      rw [e]; exact sub_mem (sub_mem hh (hz 3 (by decide))) (hz 4 (by decide))
    have hq : 6 * v 2 ∈ ZZ := by
      have e : 6 * v 2 = -((v 3 - v 2) + (v 4 - v 2) + (v 5 - v 2) + (v 6 - v 2) + (v 7 - v 2)) := by
        linarith
      rw [e]
      exact neg_mem (add_mem (add_mem (add_mem (add_mem (hz 3 (by decide)) (hz 4 (by decide)))
        (hz 5 (by decide))) (hz 6 (by decide))) (hz 7 (by decide)))
    simp only [Fin.sum_univ_eight, hrk]
    rcases hs01 with ⟨a, b⟩ | ⟨a, b⟩
    · have e : v 0 * (1/2 - s 0) + v 1 * (1/2 - s 1) + v 2 * (1/2 - s 2) + v 3 * (1/2 - s 3)
          + v 4 * (1/2 - s 4) + v 5 * (1/2 - s 5) + v 6 * (1/2 - s 6) + v 7 * (1/2 - s 7)
          = (v 0 + 3 * v 2) - 6 * v 2 - (s 3 * (v 3 - v 2) + s 4 * (v 4 - v 2) + s 5 * (v 5 - v 2)
            + s 6 * (v 6 - v 2) + s 7 * (v 7 - v 2)) := by
        rw [a, b]; linear_combination (1/2) * hs' - h01s - (v 2) * hss
      rw [e]; exact sub_mem (sub_mem hp hq) hT
    · have e : v 0 * (1/2 - s 0) + v 1 * (1/2 - s 1) + v 2 * (1/2 - s 2) + v 3 * (1/2 - s 3)
          + v 4 * (1/2 - s 4) + v 5 * (1/2 - s 5) + v 6 * (1/2 - s 6) + v 7 * (1/2 - s 7)
          = -(v 0 + 3 * v 2) - (s 3 * (v 3 - v 2) + s 4 * (v 4 - v 2) + s 5 * (v 5 - v 2)
            + s 6 * (v 6 - v 2) + s 7 * (v 7 - v 2)) := by
        rw [a, b]; linear_combination (1/2) * hs' - (v 2) * hss
      rw [e]; exact sub_mem (neg_mem hp) hT

lemma small_int {t : ℝ} (h : t = -1 ∨ t = 0 ∨ t = 1) : t ∈ ZZ := by
  rcases h with h | h | h <;> rw [h]
  · simpa using int_mem (-1)
  · exact zero_mem _
  · simpa using int_mem 1

lemma R6_mem : ∀ f ∈ R6, vec f ∈ E6roots := by
  intro f hf
  have h7 : vec f ∈ E7roots := by
    simp only [R6, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨p, hp, rfl⟩ | ⟨S, hS, rfl⟩
    · have : p.1 ≠ p.2 := by revert p; decide
      exact Or.inl ⟨p.1, p.2, this, fun k => rfl⟩
    · refine Or.inr ⟨fun k => ?_, ?_⟩
      · simp only [vec_apply, hr]; split_ifs <;> norm_num
      · revert S; simp only [S6, List.mem_cons, List.mem_nil_iff, or_false]
        intro S hS
        rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [vec_apply, hr, Fin.sum_univ_eight] <;> norm_num
  refine ⟨h7, ?_⟩
  simp only [vec_apply]
  revert f
  simp only [R6, P6, S6, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false]
  rintro f (⟨p, hp, rfl⟩ | ⟨S, hS, rfl⟩) _
  · rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [eA]
  · rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [hr] <;> norm_num

lemma D27_mem : ∀ f ∈ D27, vec f ∈ E6dualMin := by
  intro f hf
  have key : ∑ k, f k = 0 ∧ f 0 + f 1 = 0 ∧ ∑ k, f k ^ 2 = 4/3 ∧
      (f 0 - f 1 = -1 ∨ f 0 - f 1 = 0 ∨ f 0 - f 1 = 1) ∧
      (f 2 - f 3 = -1 ∨ f 2 - f 3 = 0 ∨ f 2 - f 3 = 1) ∧
      (f 3 - f 4 = -1 ∨ f 3 - f 4 = 0 ∨ f 3 - f 4 = 1) ∧
      (f 4 - f 5 = -1 ∨ f 4 - f 5 = 0 ∨ f 4 - f 5 = 1) ∧
      (f 5 - f 6 = -1 ∨ f 5 - f 6 = 0 ∨ f 5 - f 6 = 1) ∧
      (f 6 - f 7 = -1 ∨ f 6 - f 7 = 0 ∨ f 6 - f 7 = 1) ∧
      (∑ k, f k * hr {0,2,3,4} k = -1 ∨ ∑ k, f k * hr {0,2,3,4} k = 0 ∨
        ∑ k, f k * hr {0,2,3,4} k = 1) := by
    revert f
    simp only [D27, P15, A6, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false]
    rintro f ((⟨p, hp, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [dA, hr, Fin.sum_univ_eight] <;> norm_num
    · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [dB, hr, Fin.sum_univ_eight] <;> norm_num
    · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [dC, hr, Fin.sum_univ_eight] <;> norm_num
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := key
  refine ⟨by simpa using k1, by simpa using k2, by rw [nsq]; simpa using k3, fun r hr => ?_⟩
  have := int6root f k1 k2 (small_int k4) (small_int k5) (small_int k6) (small_int k7)
    (small_int k8) (small_int k9) (small_int k10) r hr
  obtain ⟨n, hn⟩ := mem_ZZ.1 this
  exact ⟨n, by rw [inner_eq]; simpa using hn⟩

lemma sph6 {y : E} (h : y ∈ sphere6) : ∑ k, y k = 0 ∧ y 0 + y 1 = 0 ∧ ∑ k, y k ^ 2 = 2 := by
  obtain ⟨h1, h2, h3⟩ := h; exact ⟨h1, h2, by rw [← nsq]; exact h3⟩

lemma E6_neg {r : E} (h : r ∈ E6roots) : -r ∈ E6roots :=
  ⟨E7_neg h.1, by simp only [PiLp.neg_apply]; linarith [h.2]⟩

lemma dual6_le {v r : E} (hv : v ∈ E6dualMin) (hr : r ∈ E6roots) : ∑ k, v k * r k ≤ 1 := by
  obtain ⟨_, _, hvn, hvi⟩ := hv
  obtain ⟨n, hn⟩ := hvi r hr
  have cs := real_inner_mul_inner_self_le v r
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hvn, nsq r, E7_sq hr.1, hn] at cs
  rw [← inner_eq, hn]
  by_contra hc; push Not at hc
  have : (2 : ℤ) ≤ n := by
    by_contra h2; push Not at h2; have : n ≤ 1 := by omega
    have : (n : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  have : (2 : ℝ) ≤ n := by exact_mod_cast this
  nlinarith

lemma dual6_neg {v : E} (hv : v ∈ E6dualMin) : -v ∈ E6dualMin := by
  obtain ⟨h1, h0, h2, h3⟩ := hv
  refine ⟨by simp [Finset.sum_neg_distrib, h1], by simp only [PiLp.neg_apply]; linarith,
    by rw [norm_neg]; exact h2, fun r hr => ?_⟩
  obtain ⟨n, hn⟩ := h3 r hr
  exact ⟨-n, by rw [inner_neg_left, hn]; push_cast; ring⟩

noncomputable def c3 : ℝ := Real.sqrt (3/2)
lemma c3_pos : 0 < c3 := Real.sqrt_pos.2 (by norm_num)
lemma c3_sq : c3 ^ 2 = 3/2 := Real.sq_sqrt (by norm_num)

lemma D_dual6 (y v : E) (hy : ∑ k, y k ^ 2 = 2) (hv : ∑ k, v k ^ 2 = 4/3) :
    ∑ k, (y k - (Real.sqrt (3/2) • v) k) ^ 2 = 4 - 2 * c3 * ∑ k, y k * v k := by
  rw [D_smul, hy, hv, show Real.sqrt (3/2) = c3 from rfl, c3_sq]; ring

theorem case3 : Farthest sphere6 E6roots = scaled (Real.sqrt (3 / 2)) E6dualMin := by
  have hd : vec (dB 2) ∈ E6dualMin := D27_mem _ (by simp [D27, A6])
  refine farthest_eq (4 - 2 * c3) ?_ ?_ ?_ ?_ ?_
  · exact ⟨Real.sqrt (3/2) • vec (dB 2), ⟨vec (dB 2), hd, rfl⟩⟩
  · exact ⟨vec (eA 0 1), R6_mem (eA 0 1) (by simp [R6, P6])⟩
  · intro y hy
    obtain ⟨hys, hy01, hyq⟩ := sph6 hy
    by_contra hcon; push Not at hcon
    have hlt : ∀ f ∈ R6, (∑ k, y k * f k) ^ 2 < 3/2 := by
      intro f hf
      have h1 := hcon _ (R6_mem f hf)
      have h2 := hcon _ (E6_neg (R6_mem f hf))
      rw [D_root y _ hyq (E7_sq (R6_mem f hf).1)] at h1
      rw [D_root y _ hyq (E7_sq (E6_neg (R6_mem f hf)).1)] at h2
      simp only [vec_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 h2
      rw [← c3_sq]; nlinarith [c3_pos]
    obtain ⟨m1, m2⟩ := momR6 (fun k => y k) hys hy01
    rw [hyq] at m1 m2
    exact list_lt R6 (fun k => y k) (3/2) hlt (by rw [m2]; norm_num) (by rw [m1]; norm_num)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hvs, hv01, hvn, _⟩ := hv
    have hvq : ∑ k, v k ^ 2 = 4/3 := by rw [← nsq]; exact hvn
    have e1 : ∑ k, ((Real.sqrt (3/2)) • v) k ^ 2 = 2 := by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hvq]
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    refine ⟨⟨?_, ?_, ?_⟩, fun a ha => ?_⟩
    · simp [← Finset.mul_sum, hvs]
    · simp only [PiLp.smul_apply, smul_eq_mul]; rw [← mul_add, hv01, mul_zero]
    · rw [nsq]; exact e1
    · rw [dsq]
      have e2 : ∑ k, ((Real.sqrt (3/2)) • v) k * a k = c3 * ∑ k, v k * a k := by
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, c3]; ring_nf
      rw [e1, E7_sq ha.1, e2]
      have := dual6_le ⟨hvs, hv01, hvn, ‹_›⟩ ha
      nlinarith [c3_pos]
  · intro x hx hall
    obtain ⟨hxs, hx01, hxq⟩ := sph6 hx
    have hle : ∀ f ∈ R6, (∑ k, x k * f k) ^ 2 ≤ 3/2 := by
      intro f hf
      have h1 := hall _ (R6_mem f hf)
      have h2 := hall _ (E6_neg (R6_mem f hf))
      rw [D_root x _ hxq (E7_sq (R6_mem f hf).1)] at h1
      rw [D_root x _ hxq (E7_sq (E6_neg (R6_mem f hf)).1)] at h2
      simp only [vec_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 h2
      rw [← c3_sq]; nlinarith [c3_pos]
    obtain ⟨m1, m2⟩ := momR6 (fun k => x k) hxs hx01
    rw [hxq] at m2
    have hc := list_le R6 (fun k => x k) (3/2) hle (by rw [m2]; norm_num)
    set w : Fin 8 → ℝ := fun k => c3⁻¹ * x k with hw
    have hci : c3⁻¹ ^ 2 = 2/3 := by rw [inv_pow, c3_sq]; norm_num
    have hwf : ∀ f ∈ R6, ∑ k, w k * f k ∈ ZZ := by
      intro f hf
      apply sq_cases
      have e : ∑ k, w k * f k = c3⁻¹ * ∑ k, x k * f k := by
        simp only [hw, Finset.mul_sum]; ring_nf
      rw [e, mul_pow, hci]
      rcases hc f hf with h | h <;> rw [h] <;> norm_num
    have hpair : ∀ i j : Fin 8, (i, j) ∈ P6 → w i - w j ∈ ZZ := by
      intro i j hij
      have := hwf (eA i j) (List.mem_append_left _ (List.mem_map.2 ⟨(i, j), hij, rfl⟩))
      rwa [sum_eA] at this
    have hws : ∑ k, w k = 0 := by simp [hw, ← Finset.mul_sum, hxs]
    have hw01 : w 0 + w 1 = 0 := by simp only [hw]; rw [← mul_add, hx01, mul_zero]
    have hint := int6root w hws hw01 (hpair 0 1 (by decide)) (hpair 2 3 (by decide))
      (hpair 3 4 (by decide)) (hpair 4 5 (by decide)) (hpair 5 6 (by decide)) (hpair 6 7 (by decide))
      (hwf _ (List.mem_append_right _ (List.mem_map.2 ⟨{0,2,3,4}, by decide, rfl⟩)))
    refine ⟨c3⁻¹ • x, ⟨?_, ?_, ?_, fun r hr => ?_⟩, ?_⟩
    · simp [← Finset.mul_sum, hxs]
    · simp only [PiLp.smul_apply, smul_eq_mul]; rw [← mul_add, hx01, mul_zero]
    · rw [nsq]; simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hxq, hci]
      norm_num
    · obtain ⟨n, hn⟩ := mem_ZZ.1 (hint r hr)
      exact ⟨n, by rw [inner_eq]; simpa [hw] using hn⟩
    · show Real.sqrt (3/2) • (c3⁻¹ • x) = x
      rw [smul_smul, show Real.sqrt (3/2) = c3 from rfl, mul_inv_cancel₀ c3_pos.ne', one_smul]

theorem case4 : Farthest sphere6 (scaled (Real.sqrt (3 / 2)) E6dualMin) = E6roots := by
  have hd : vec (dB 2) ∈ E6dualMin := D27_mem _ (by simp [D27, A6])
  have dq : ∀ {v : E}, v ∈ E6dualMin → ∑ k, v k ^ 2 = 4/3 := fun hv => by rw [← nsq]; exact hv.2.2.1
  refine farthest_eq (4 - 2 * c3) ?_ ?_ ?_ ?_ ?_
  · exact ⟨vec (eA 0 1), R6_mem (eA 0 1) (by simp [R6, P6])⟩
  · exact ⟨Real.sqrt (3/2) • vec (dB 2), ⟨vec (dB 2), hd, rfl⟩⟩
  · intro y hy
    obtain ⟨hys, hy01, hyq⟩ := sph6 hy
    by_contra hcon; push Not at hcon
    have hlt : ∀ f ∈ D27, (∑ k, y k * f k) ^ 2 < 1 := by
      intro f hf
      have hm := D27_mem f hf
      have h1 := hcon _ ⟨_, hm, rfl⟩
      have h2 := hcon _ ⟨_, dual6_neg hm, rfl⟩
      simp only at h1 h2
      rw [D_dual6 y _ hyq (dq hm)] at h1
      rw [D_dual6 y _ hyq (dq (dual6_neg hm))] at h2
      simp only [vec_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 h2
      have := c3_pos
      have a1 : ∑ k, y k * f k < 1 := by nlinarith
      have a2 : -(∑ k, y k * f k) < 1 := by nlinarith
      nlinarith
    obtain ⟨m1, m2⟩ := momD27 (fun k => y k) hys hy01
    rw [hyq] at m1 m2
    exact list_lt D27 (fun k => y k) 1 hlt (by rw [m2]; norm_num) (by rw [m1]; norm_num)
  · intro r hr
    refine ⟨⟨E7_sum hr.1, hr.2, by rw [nsq]; exact E7_sq hr.1⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    simp only
    rw [D_dual6 r v (E7_sq hr.1) (dq hv)]
    have := dual6_le hv hr
    have e : ∑ k, r k * v k = ∑ k, v k * r k := Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [e]; nlinarith [c3_pos]
  · intro x hx hall
    obtain ⟨hxs, hx01, hxq⟩ := sph6 hx
    have hle : ∀ f ∈ D27, (∑ k, x k * f k) ^ 2 ≤ 1 := by
      intro f hf
      have hm := D27_mem f hf
      have h1 := hall _ ⟨_, hm, rfl⟩
      have h2 := hall _ ⟨_, dual6_neg hm, rfl⟩
      simp only at h1 h2
      rw [D_dual6 x _ hxq (dq hm)] at h1
      rw [D_dual6 x _ hxq (dq (dual6_neg hm))] at h2
      simp only [vec_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 h2
      have := c3_pos
      have a1 : ∑ k, x k * f k ≤ 1 := by nlinarith
      have a2 : -(∑ k, x k * f k) ≤ 1 := by nlinarith
      nlinarith
    obtain ⟨m1, m2⟩ := momD27 (fun k => x k) hxs hx01
    rw [hxq] at m2
    have hc := list_le D27 (fun k => x k) 1 hle (by rw [m2]; norm_num)
    have hz : ∀ f ∈ D27, ∑ k, x k * f k ∈ ZZ := fun f hf => sq_cases (hc f hf)
    have hs' := hxs
    simp only [Fin.sum_univ_eight] at hs'
    have hC : ∀ a : Fin 8, a ∈ A6 → x 0 + x a ∈ ZZ := by
      intro a ha
      have := neg_mem (hz (dC a) (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)))
      convert this using 1
      revert a; simp only [A6, List.mem_cons, List.mem_nil_iff, or_false]
      rintro a (rfl|rfl|rfl|rfl|rfl|rfl) - <;> simp [dC, Fin.sum_univ_eight] <;> linarith
    have h12 : x 1 + x 2 ∈ ZZ := by
      have := hz (dB 2) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨2, by simp [A6], rfl⟩)))
      convert this using 1
      simp [dB, Fin.sum_univ_eight]; linarith
    have h01 : x 0 + x 1 ∈ ZZ := by rw [hx01]; exact zero_mem _
    have h7 := int7 (fun k => x k) hxs hxq h01 (hC 2 (by simp [A6])) (hC 3 (by simp [A6]))
      (hC 4 (by simp [A6])) (hC 5 (by simp [A6])) (hC 6 (by simp [A6])) (hC 7 (by simp [A6])) h12
    exact ⟨h7, hx01⟩

end H346267

theorem OMA.solution : type_of% @OMA.S_mo_346267.main :=
  ⟨⟨H346267.case1, H346267.case2⟩, ⟨H346267.case3, H346267.case4⟩⟩
