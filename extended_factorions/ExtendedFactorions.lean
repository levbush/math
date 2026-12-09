import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ExtendedFactorions

open Nat

/-- The factorial sum of a list of decimal blocks. Digits and blocks are
ordered least significant first, as in `Nat.digits`. -/
def cost (blocks : List (List ℕ)) : ℕ :=
  (blocks.map fun block => (Nat.ofDigits 10 block)!).sum

/-- A182478: the digits can be partitioned into nonempty blocks whose
factorials sum to the original number. A block may have leading zeros. -/
def IsExtendedFactorion (n : ℕ) : Prop :=
  0 < n ∧ ∃ blocks : List (List ℕ),
    blocks.flatten = Nat.digits 10 n ∧
    (∀ block ∈ blocks, block ≠ []) ∧ cost blocks = n

private def SmallPartition (digits : List ℕ) (s : ℕ) : Prop :=
  ∃ blocks : List (List ℕ), blocks.flatten = digits ∧
    (∀ b ∈ blocks, 0 < b.length ∧ b.length ≤ 2) ∧ cost blocks = s

private theorem SmallPartition.append {x y : List ℕ} {a b : ℕ}
    (hx : SmallPartition x a) (hy : SmallPartition y b) :
    SmallPartition (x ++ y) (a + b) := by
  obtain ⟨xs, rfl, hxs, rfl⟩ := hx
  obtain ⟨ys, rfl, hys, rfl⟩ := hy
  refine ⟨xs ++ ys, by simp, ?_, by simp [cost]⟩
  intro block hb
  rcases List.mem_append.mp hb with h | h
  · exact hxs _ h
  · exact hys _ h

private theorem small_empty : SmallPartition [] 0 := ⟨[], rfl, by simp, rfl⟩

private theorem small_single (a : ℕ) : SmallPartition [a] (a !) :=
  ⟨[[a]], rfl, by simp, by simp [cost, Nat.ofDigits]⟩

private theorem small_pair (a b : ℕ) : SmallPartition [a, b] ((a + 10 * b)!) :=
  ⟨[[a, b]], rfl, by simp, by simp [cost, Nat.ofDigits]⟩

private def Covers (ds : List ℕ) (lo width : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ lo + width → SmallPartition ds s

private theorem Covers.append_fixed {ds tail : List ℕ} {lo w c : ℕ}
    (h : Covers ds lo w) (ht : SmallPartition tail c) :
    Covers (ds ++ tail) (lo + c) w := by
  intro s h₁ h₂
  have hp := (h (s - c) (by omega) (by omega)).append ht
  rwa [Nat.sub_add_cancel (by omega : c ≤ s)] at hp

private theorem Covers.append_choice {ds tail : List ℕ} {lo w a b : ℕ}
    (h : Covers ds lo w) (ha : SmallPartition tail a) (hb : SmallPartition tail b)
    (hle : a ≤ b) (hgap : b - a ≤ w + 1) :
    Covers (ds ++ tail) (lo + a) (w + (b - a)) := by
  intro s h₁ h₂
  by_cases hs : s ≤ lo + a + w
  · exact h.append_fixed ha s h₁ hs
  · exact h.append_fixed hb s (by omega) (by omega)

private theorem zeros_cover (k : ℕ) : Covers (List.replicate (2 * k) 0) k k := by
  induction k with
  | zero =>
    intro s h₁ h₂
    have : s = 0 := by omega
    subst s
    exact small_empty
  | succ k ih =>
    have h₁ : SmallPartition [0, 0] 1 := small_pair 0 0
    have h₂ : SmallPartition [0, 0] 2 := ⟨[[0], [0]], rfl, by simp, rfl⟩
    have h := ih.append_choice h₁ h₂ (by omega) (by omega)
    simpa [Nat.mul_succ, List.replicate_add] using h

private theorem factorial_le_nine {a : ℕ} (ha : a < 10) : a ! ≤ 362880 := by
  exact (Nat.factorial_le (show a ≤ 9 by omega)).trans (by decide : 9! ≤ 362880)

private theorem pair_values {a b : ℕ} (ha : a < 10) (hb : b < 10) :
    ∃ u v, SmallPartition [a, b] u ∧ SmallPartition [a, b] v ∧
      u ≤ 2 * 362880 ∧ u < v ∧ v - u ≤ 99! := by
  have hsplit : SmallPartition [a, b] (a ! + b !) :=
    (small_single a).append (small_single b)
  by_cases hz : b = 0
  · subst b
    refine ⟨a !, a ! + 1, ?_, hsplit, ?_, by omega, ?_⟩
    · simpa using small_pair a 0
    · have := factorial_le_nine ha
      omega
    · simpa using Nat.succ_le_of_lt (Nat.factorial_pos 99)
  · let v := a + 10 * b
    have hv : 10 ≤ v ∧ v ≤ 99 ∧ a < v ∧ b < v := by dsimp [v]; omega
    have hfa := Nat.factorial_le (show a ≤ v - 1 by omega)
    have hfb := Nat.factorial_le (show b ≤ v - 1 by omega)
    have heq : v ! = v * (v - 1)! := by
      conv_lhs => rw [show v = (v - 1) + 1 by omega, Nat.factorial_succ]
      rw [show v - 1 + 1 = v by omega]
    refine ⟨a ! + b !, v !, hsplit, small_pair a b, ?_, ?_, ?_⟩
    · have := factorial_le_nine ha
      have := factorial_le_nine hb
      omega
    · have hpos := Nat.factorial_pos (v - 1)
      rw [heq]
      have hmul := Nat.mul_le_mul_right ((v - 1)!) hv.1
      omega
    · exact (Nat.sub_le ..).trans (Nat.factorial_le hv.2.1)

/-- Appending decimal pairs extends a sufficiently wide interval by at
least one for each pair. The low endpoint costs at most `9!` per digit. -/
private theorem cover_pairs (xs : List ℕ) (hd : ∀ a ∈ xs, a < 10)
    (p : List ℕ) (lo w : ℕ) (h : Covers p lo w) (hw : 99! ≤ w)
    (hlo : lo ≤ p.length * 362880) :
    ∃ l, Covers (p ++ xs) l (w + xs.length / 2) ∧
      l ≤ (p.length + xs.length) * 362880 := by
  match xs with
  | [] => exact ⟨lo, by simpa using h, by simpa using hlo⟩
  | [a] =>
    refine ⟨lo + a !, by simpa using h.append_fixed (small_single a), ?_⟩
    have := factorial_le_nine (hd a (by simp))
    simp only [List.length_singleton]
    omega
  | a :: b :: tail =>
    obtain ⟨u, v, hu, hv, huBound, huv, hvBound⟩ :=
      pair_values (hd a (by simp)) (hd b (by simp))
    have h' := h.append_choice hu hv (Nat.le_of_lt huv) (by omega)
    have hlo' : lo + u ≤ (p ++ [a, b]).length * 362880 := by simp; omega
    obtain ⟨l, hl, hlBound⟩ := cover_pairs tail (fun i hi => hd i (by simp [hi]))
      (p ++ [a, b]) (lo + u) (w + (v - u)) h' (by omega) hlo'
    refine ⟨l, ?_, ?_⟩
    · intro s hs hs'
      have hs'' : s ≤ l + (w + (v - u) + tail.length / 2) := by simp at hs'; omega
      simpa [List.append_assoc] using hl s hs hs''
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlBound

private theorem singleton_partition (ds : List ℕ) (hd : ∀ i ∈ ds, i < 10) :
    ∃ s, SmallPartition ds s ∧ s ≤ ds.length * 362880 := by
  induction ds with
  | nil => exact ⟨0, small_empty, by simp⟩
  | cons a ds ih =>
    obtain ⟨s, hs, hsBound⟩ := ih (fun i hi => hd i (by simp [hi]))
    have ha := factorial_le_nine (hd a (by simp))
    exact ⟨a ! + s, (small_single a).append hs, by simp; omega⟩

private theorem ten_pow_dvd_factorial (k : ℕ) : 10 ^ k ∣ (10 * k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_dvd_mul ih (by decide : 10 ∣ 10!)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem digit_growth (j : ℕ) : 1000000000 * (12 + j) ≤ 10 ^ (11 + j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 11 + (j + 1) = (11 + j) + 1 by omega, pow_succ]
    calc
      1000000000 * (12 + (j + 1)) ≤ 1000000000 * (12 + j) * 10 := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem digit_bounds {m : ℕ} (hm : 10 ^ 11 ≤ m)
    (d : ℕ) (hd : d = (Nat.digits 10 m).length) :
    1000000000 * d ≤ m ∧ 10 ^ d ≤ 10 * m := by
  have hd₁ : 11 < d := by
    rw [hd, Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hm
  have hpow : 10 ^ (d - 1) ≤ m := by
    apply (Nat.lt_digits_length_iff (by decide : 1 < 10) m).mp
    omega
  have hg := digit_growth (d - 12)
  rw [show 12 + (d - 12) = d by omega, show 11 + (d - 12) = d - 1 by omega] at hg
  refine ⟨hg.trans hpow, ?_⟩
  calc
    10 ^ d = 10 ^ (d - 1) * 10 := by
      rw [← pow_succ, show d - 1 + 1 = d by omega]
    _ ≤ 10 * m := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 10 hpow

private theorem factorial_length_lower {m : ℕ} (hm : 2 * 10 ^ 200 ≤ m) :
    100 * m < (Nat.digits 10 m !).length := by
  let a : ℕ := 10 ^ 200
  change 2 * a ≤ m at hm
  apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
  calc
    10 ^ (100 * m) ≤ 10 ^ (200 * (m - a)) := by
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = a ^ (m - a) := by
      change 10 ^ (200 * (m - a)) = (10 ^ 200) ^ (m - a)
      rw [pow_mul]
    _ ≤ a ! * a ^ (m - a) := by
      simpa using Nat.mul_le_mul_right (a ^ (m - a)) (Nat.factorial_pos a)
    _ ≤ m ! := Nat.factorial_mul_pow_sub_le_factorial (by omega)

private theorem factorial_length_upper {m : ℕ} (hm : m ≠ 0) :
    (Nat.digits 10 m !).length ≤ (Nat.digits 10 m).length * m := by
  apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
  rw [pow_mul]
  exact (Nat.factorial_le_pow m).trans_lt
    (Nat.pow_lt_pow_left (Nat.lt_base_pow_length_digits (by decide)) hm)

private theorem padded_append {l n m : ℕ} (hn : n < 10 ^ l) (hm : 0 < m) :
    Nat.digitsAppend 10 l n ++ Nat.digits 10 m = Nat.digits 10 (n + 10 ^ l * m) := by
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hn
  simpa [Nat.digitsAppend, List.append_assoc, Nat.add_sub_cancel' hlen] using
    (Nat.digits_append_zeroes_append_digits (k := l - (Nat.digits 10 n).length)
      (n := n) (by decide : 1 < 10) hm)

private theorem construct {m k : ℕ} (hm : 10 ^ 11 ≤ m) (hk : 99! ≤ k)
    (hkm : 40 * k ≤ m) (hlarge : 100 * m < (Nat.digits 10 m !).length) :
    ∃ r tail, r ≤ (Nat.digits 10 m !).length * 362880 + 20 * m ∧
      (Nat.digits 10 m :: tail).flatten = Nat.digits 10 (m ! + r) ∧
      (∀ b ∈ tail, 0 < b.length ∧ b.length ≤ 2) ∧
      cost (Nat.digits 10 m :: tail) = m ! + r := by
  let d := (Nat.digits 10 m).length
  let D := (Nat.digits 10 m !).length
  let B : ℕ := 10 ^ d
  let z := 2 * d + 2 * k
  have hmpos : 0 < m := by omega
  have hBpos : 0 < B := by exact pow_pos (by decide) _
  have hmB : m < B := Nat.lt_base_pow_length_digits (by decide)
  obtain ⟨hd, hB⟩ := digit_bounds hm d rfl
  have hD : D ≤ d * m := factorial_length_upper hmpos.ne'
  have hz : 10 * z ≤ m := by dsimp [z]; omega
  obtain ⟨x, hx⟩ := (ten_pow_dvd_factorial z).trans (Nat.factorial_dvd_factorial hz)
  have hxpos : 0 < x := by
    by_contra! h
    have : x = 0 := by omega
    simp [this, Nat.factorial_ne_zero] at hx
  let xs := Nat.digits 10 x
  have hlen : D = z + xs.length := by
    dsimp [D, xs]
    rw [hx, Nat.digits_base_pow_mul (by decide : 1 < 10) hxpos]
    simp
  obtain ⟨L, hcover, hL⟩ := cover_pairs xs
    (fun _ hi => Nat.digits_lt_base (by decide : 1 < 10) hi)
    (List.replicate (2 * k) 0) k k (zeros_cover k) hk (by simp; omega)
  rw [List.length_replicate] at hL
  have hwide : d * 362880 + 2 * B ≤ k + xs.length / 2 := by
    change 100 * m < D at hlarge
    dsimp [z] at hlen hz
    omega
  let cutoff := L + d * 362880
  let a := cutoff / B + 1
  let r := m + B * a
  have hdiv := Nat.mod_add_div cutoff B
  have hmod := Nat.mod_lt cutoff hBpos
  have hr : r = m + B * (cutoff / B) + B := by simp [r, a, Nat.mul_add, Nat.add_assoc]
  have hr₁ : cutoff ≤ r := by omega
  have hr₂ : r ≤ cutoff + 2 * B := by omega
  have hrD : r ≤ D * 362880 + 2 * B := by
    dsimp [cutoff, z] at hr₂ hlen
    omega
  have hcoeff : d * 362880 + 2 < B := by omega
  have hrB : r < B * B := calc
    r ≤ D * 362880 + 2 * B := hrD
    _ ≤ (d * B) * 362880 + 2 * B := by
      have hDB := hD.trans (Nat.mul_le_mul_left d hmB.le)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right 362880 hDB) _
    _ = B * (d * 362880 + 2) := by ring
    _ < B * B := Nat.mul_lt_mul_of_pos_left hcoeff hBpos
  have ha : a < B := by
    by_contra! hab
    have hprod := Nat.mul_le_mul_left B hab
    have hsum : B * a ≤ r := by simp [r]
    omega
  let suffix := Nat.digitsAppend 10 d a
  obtain ⟨S, hS, hSbound⟩ := singleton_partition suffix
    (fun i hi => Nat.lt_of_mem_digitsAppend (by decide : 1 < 10) d i hi)
  have hslen : suffix.length = d := Nat.length_digitsAppend (by decide) d ha
  rw [hslen] at hSbound
  have hprefix := hcover (r - S) (by dsimp [cutoff] at hr₁; omega)
    (by dsimp [cutoff] at hr₂; omega)
  obtain ⟨tail, htail, hblocks, hcost⟩ := hS.append hprefix
  have hdigs :
      Nat.digits 10 m ++ suffix ++ (List.replicate (2 * k) 0 ++ xs) =
        Nat.digits 10 (m ! + r) := by
    let y := 10 ^ (2 * k) * x
    have hy : 0 < y := Nat.mul_pos (pow_pos (by decide) _) hxpos
    have hyD := Nat.digits_base_pow_mul (b := 10) (k := 2 * k) (by decide) hxpos
    have hay : 0 < a + B * y := Nat.add_pos_right _ (Nat.mul_pos hBpos hy)
    rw [List.append_assoc, ← hyD]
    change Nat.digits 10 m ++ (suffix ++ Nat.digits 10 y) = _
    rw [padded_append ha hy]
    have hpad : Nat.digitsAppend 10 d m = Nat.digits 10 m := by simp [Nat.digitsAppend, d]
    rw [← hpad, padded_append hmB hay]
    congr 1
    rw [hx]
    dsimp [z, r, B, y]
    rw [pow_add, pow_mul]
    norm_num
    ring
  have hb20 : 2 * B ≤ 20 * m := by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 2 hB
  refine ⟨r, tail, hrD.trans (Nat.add_le_add_left hb20 _), ?_, hblocks, ?_⟩
  · simpa only [List.flatten_cons, htail, List.append_assoc] using hdigs
  · simp only [cost, List.map_cons, List.sum_cons, Nat.ofDigits_digits] at hcost ⊢
    omega

/-- Every sufficiently large integer occurs as the final block of an
extended factorion close to its factorial. All other blocks have width at most two. -/
theorem exists_final_block :
    ∃ threshold : ℕ, ∀ m ≥ threshold,
      ∃ r tail, r ≤ (Nat.digits 10 m !).length * 362880 + 20 * m ∧
        (Nat.digits 10 m :: tail).flatten = Nat.digits 10 (m ! + r) ∧
        (∀ b ∈ tail, 0 < b.length ∧ b.length ≤ 2) ∧
        cost (Nat.digits 10 m :: tail) = m ! + r := by
  refine ⟨max (10 ^ 11) (max (40 * 99!) (2 * 10 ^ 200)), ?_⟩
  intro m hm
  have h := (le_max_right _ _).trans hm
  exact construct ((le_max_left _ _).trans hm) (le_refl (99!))
    ((le_max_left _ _).trans h) (factorial_length_lower ((le_max_right _ _).trans h))

theorem unbounded : ∀ bound : ℕ, ∃ n > bound, IsExtendedFactorion n := by
  intro bound
  obtain ⟨threshold, h⟩ := exists_final_block
  let m := threshold + bound + 1
  obtain ⟨r, tail, -, hflat, ht, hcost⟩ := h m (by dsimp [m]; omega)
  have hpositive : 0 < m := by dsimp [m]; omega
  have hbound : bound < m ! + r := by
    have hfac := Nat.self_le_factorial m
    have hmb : bound < m := by dsimp [m]; omega
    omega
  refine ⟨m ! + r, hbound, by omega, Nat.digits 10 m :: tail, hflat, ?_, hcost⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.digits_ne_nil_iff_ne_zero.mpr hpositive.ne'
  · intro he
    have hlen := (ht _ hb).1
    simp [he] at hlen

theorem infinite : {n | IsExtendedFactorion n}.Infinite := by
  exact Set.infinite_of_not_bddAbove (by
    rintro ⟨b, hb⟩
    obtain ⟨n, hn, hp⟩ := unbounded b
    exact (not_le_of_gt hn) (hb hp))

end ExtendedFactorions

#print axioms ExtendedFactorions.exists_final_block
#print axioms ExtendedFactorions.infinite
