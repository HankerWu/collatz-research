import FromBeacon

namespace CubicExternal
open Finset Divergence Synthesis Review LaplaceExternal
open scoped Classical
noncomputable section

variable {A : Finset ℕ} {i j t x y z : ℕ}

/-- Two visits to the same landmark before a common reading. The observation
includes day t itself, which must also be free of repetitions. -/
theorem early (sx : SimpleInputs x (t+1)) (sy : SimpleInputs y (t+1))
    (hi : i ≤ t) (hj : j ≤ t) (hx : U^[i] x = z) (hy : U^[j] y = z) :
    Bits.marked t x = Bits.marked t y ↔ (i,oddCount i x) = (j,oddCount j y) := by
  have split (a k : ℕ) (h : k ≤ t) (e : U^[k] a = z) :
      Bits.marked t a = (U^[t-k] z,oddCount k a + oddCount (t-k) z) := by
    simpa only [Nat.add_sub_of_le h,e] using Bits.marked_add k (t-k) a
  have aux (a k l : ℕ) (s : SimpleInputs a (t+1)) (h : k ≤ l) (hl : l ≤ t)
      (e : U^[k] a = z) (f : U^[t] a = U^[t-l] z) : k = l := by
    have w := s t (by omega) (t-l+k) (by omega) (by
      rw [Function.iterate_add_apply, e, f])
    omega
  constructor
  · intro h
    have same : i = j := by
      rcases le_total i j with a|a
      · apply aux x i j sx a hj hx
        exact congrArg Prod.fst (h.trans (split y j hj hy))
      · symm
        apply aux y j i sy a hi hy
        exact congrArg Prod.fst (h.symm.trans (split x i hi hx))
    rw [split x i hi hx, split y j hj hy] at h
    subst j
    exact Prod.ext rfl (Nat.add_right_cancel (congrArg Prod.snd h))
  · intro h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    rw [split x i hi hx, split y i hj hy, h]

/-- When both first visits are still in the future, equality of present
readings only implies equality of the future labels, not conversely. -/
theorem late (hi : t < i) (hj : t < j) (hx : U^[i] x = z) (hy : U^[j] y = z)
    (fx : ∀ k < i, U^[k] x ≠ z) (fy : ∀ k < j, U^[k] y ≠ z)
    (h : Bits.marked t x = Bits.marked t y) :
    (i,oddCount i x) = (j,oddCount j y) := by
  have future (k : ℕ) (hk : t ≤ k) : Bits.marked k x = Bits.marked k y := by
    obtain ⟨a,b⟩ := Prod.mk.inj h
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Bits.marked_add, Bits.marked_add, a, b]
  rcases lt_trichotomy i j with a|a|a
  · exact (fy i a ((congrArg Prod.fst (future i hi.le)).symm.trans hx)).elim
  · subst j
    exact Prod.ext rfl (Prod.mk.inj (future i hi.le)).2
  · exact (fx j a ((congrArg Prod.fst (future j hj.le)).trans hy)).elim

/-- Total weight in the cell containing x. -/
def cell (A : Finset ℕ) (tag : ℕ → ℕ × ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ y ∈ A with tag y = tag x, f y

/-- Read a marked cell at the actual common clock including the endpoint. -/
def table (t : ℕ) (x : ℕ) : ℝ :=
  cell ((Icc 1 (2^t)).filter (fun y => SimpleInputs y (t+1))) (Bits.marked t)
    (fun y => (value t y)⁻¹) x

/-- A squared test gives all ordered triples, with repetitions.
An upper-ray test gives the total mass in large cells. -/
def score (A : Finset ℕ) (tag : ℕ → ℕ × ℕ) (f : ℕ → ℝ) (Φ : ℝ → ℝ) : ℝ :=
  ∑ x ∈ A, f x * Φ (cell A tag f x)

/-- Work on one side of the reading day and one landmark at a time.
The later-arrival side permits splitting, even when every weight is exact. -/
theorem transfer (d : ℕ → ℕ)
    (hit : ∀ x ∈ A, U^[d x] x = z)
    (side : (∀ x ∈ A, d x ≤ t ∧ SimpleInputs x (t+1)) ∨
      (∀ x ∈ A, t < d x ∧ ∀ k < d x, U^[k] x ≠ z))
    (f g : ℕ → ℝ) (C : ℝ) (cost : ∀ x ∈ A, 0 ≤ f x ∧ f x ≤ C * g x)
    (Φ : ℝ → ℝ) (nonneg : ∀ u, 0 ≤ Φ u) (mono : Monotone Φ) :
    score A (Bits.marked t) f Φ ≤
      C * score A (fun x => (d x,oddCount (d x) x)) g (fun u => Φ (C*u)) := by
  let tag := fun x => (d x,oddCount (d x) x)
  have refineTag (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A)
      (e : Bits.marked t y = Bits.marked t x) : tag y = tag x := by
    rcases side with a|a
    · exact (early (a y hy).2 (a x hx).2 (a y hy).1 (a x hx).1
        (hit y hy) (hit x hx)).mp e
    · exact late (a y hy).1 (a x hx).1 (hit y hy) (hit x hx)
        (a y hy).2 (a x hx).2 e
  unfold score
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← mul_assoc]
  apply mul_le_mul (cost x hx).2 (mono ?_) (nonneg _) ((cost x hx).1.trans (cost x hx).2)
  change cell A (Bits.marked t) f x ≤ C * cell A tag g x
  unfold cell
  rw [mul_sum]
  calc
    _ ≤ ∑ y ∈ A with tag y = tag x, f y := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro y hy
        obtain ⟨ha,hb⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨ha,refineTag x hx y ha hb⟩
      · exact fun y hy _ => (cost y (mem_filter.mp hy).1).1
    _ ≤ _ := sum_le_sum fun y hy => (cost y (mem_filter.mp hy).1).2

variable {r a : ℝ}

/-- The one in the numerator pays for rounding an interval to integer
starts. The height test only needs the segment up to the observation. -/
theorem slack (hr : 25/24 ≤ r)
    (tall : ∀ j ≤ t, r^(t-j)*a ≤ (U^[j] x : ℝ)) :
    (1+Charge.cost x t)*a ≤ 8*value t x := by
  have rp : 0 < r := by linarith
  have base := tall 0 (Nat.zero_le _)
  simp only [Nat.sub_zero, Function.iterate_zero_apply] at base
  have top : (x:ℝ) ≤ value t x := by
    rw [value, Charge.endpoint]
    exact le_add_of_nonneg_right (Charge.nonneg _ _)
  have vp : 0 ≤ value t x := (Nat.cast_nonneg _).trans top
  have aux (j : ℕ) (h : j ≤ t) :
      (1+Charge.cost x j)*(r^(t-j)*a) ≤ 8*value t x := by
    induction j with
    | zero =>
      rw [Nat.sub_zero]
      have e : Charge.cost x 0 = 0 := by simp [Charge.cost]
      rw [e]
      linarith
    | succ j ih =>
      have l : j ≤ t := by omega
      specialize ih l
      have b := mul_le_mul_of_nonneg_left (tall j l) (Charge.pos x j).le
      have c : Charge.q x j * (r^(t-j)*a) ≤ value t x :=
        b.trans (BeaconExternal.price_le x l)
      have v := mul_le_mul_of_nonneg_right hr vp
      apply le_of_mul_le_mul_left _ rp
      rw [show t-j = t-(j+1)+1 by omega, pow_succ] at ih c
      rcases Charge.step x j with e|e <;> rw [e.2] <;>
        linarith only [ih,c,v,vp]
  simpa using aux t le_rfl

/-- A same-price cell satisfying a backward height barrier has small
reciprocal mass, with no loss proportional to the observation time. -/
theorem packing (hr : 25/24 ≤ r) (ha : 0 < a)
    (tall : ∀ x ∈ A, ∀ j ≤ t, r^(t-j)*a ≤ (U^[j] x : ℝ))
    (same : ∀ u ∈ A, ∀ v ∈ A, value t u = value t v) :
    ∑ u ∈ A, (value t u)⁻¹ ≤ 8/a := by
  rcases A.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty]; positivity
  let m := A.min' ne
  let n := A.max' ne
  have hm : m ∈ A := min'_mem _ _
  have hn : n ∈ A := max'_mem _ _
  have le : m ≤ n := min'_le A _ hn
  have cap : (#A:ℝ) ≤ (n:ℝ)+1-m := by
    have h := card_le_card (show A ⊆ Icc m n from fun u hu =>
      mem_Icc.mpr ⟨min'_le A u hu,le_max' A u hu⟩)
    rw [Nat.card_Icc] at h
    have hs : #A + m ≤ n + 1 := by omega
    apply le_sub_iff_add_le.mpr
    exact_mod_cast hs
  have floor : (n:ℝ) ≤ (m:ℝ)+Charge.cost m t := by
    have h := same n hn m hm
    simp only [value, Charge.endpoint] at h
    linarith only [h,Charge.nonneg n t]
  have b := slack hr (tall m hm)
  have pos : 0 < value t m := by
    have h : 0 < (1+Charge.cost m t)*a :=
      mul_pos (by linarith only [Charge.nonneg m t]) ha
    linarith only [b,h]
  rw [sum_congr rfl (show ∀ u ∈ A, (value t u)⁻¹ = (value t m)⁻¹ from
      fun u hu => congrArg Inv.inv (same u hu m hm)), sum_const,nsmul_eq_mul,
      ← div_eq_mul_inv,div_le_div_iff₀ pos ha]
  exact (mul_le_mul_of_nonneg_right (by linarith : (#A:ℝ) ≤ 1+Charge.cost m t) ha.le).trans b

/-- A square sum on one delay stratum. The first moment on the right
is to be bounded independently by the strict-arrival row estimate. -/
theorem squares (hr : 25/24 ≤ r) (ha : 0 < a)
    (tall : ∀ x ∈ A, ∀ j ≤ t, r^(t-j)*a ≤ (U^[j] x : ℝ)) :
    score A (Bits.marked t) (fun x => (value t x)⁻¹) id ≤
      (∑ x ∈ A, (value t x)⁻¹) * (8/a) := by
  rw [score, sum_mul]
  apply sum_le_sum
  intro x hx
  have v : 0 ≤ value t x := mul_nonneg (Charge.pos x t).le (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr v)
  apply packing hr ha (fun y hy => tall y (mem_filter.mp hy).1)
  intro u hu w hw
  have h := (mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm
  obtain ⟨e,f⟩ := Prod.mk.inj h
  rw [value, value, Charge.q, Charge.q, e,f]

#check early
#check late
#check cell
#check table
#check score
#check transfer
#check slack
#check packing
#check squares

#print axioms early
#print axioms late
#print axioms cell
#print axioms table
#print axioms score
#print axioms transfer
#print axioms slack
#print axioms packing
#print axioms squares

end
end CubicExternal
