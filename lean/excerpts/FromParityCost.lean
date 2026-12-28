import FromEntry

namespace ParityCostExternal
open Finset Divergence
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

variable {I J S : Finset ℕ} {p : ℝ} {D : ℕ}
  {a : ℕ → ℕ} {reads : ℕ → Finset ℕ} {g R : ℕ → ℝ} {E : Finset ℕ → ℝ}

def weight (p : ℝ) (I M : Finset ℕ) : ℝ := p ^ M.card * (1-p) ^ (I \ M).card

theorem survives (h : J ⊆ I) (p : ℝ) :
    (∑ M ∈ I.powerset, if J ⊆ M then weight p I M else 0) = p ^ J.card := by
  let g (i : ℕ) : ℝ := if i ∈ J then 0 else 1-p
  calc
    _ = ∑ M ∈ I.powerset, (∏ _i ∈ M, p) * ∏ i ∈ I \ M, g i := by
      refine sum_congr rfl fun M _ => ?_
      by_cases hm : J ⊆ M
      · have hg : (∏ i ∈ I \ M, g i) = ∏ _i ∈ I \ M, (1-p) := by
          refine prod_congr rfl fun i hi => ?_
          exact ite_eq_right (fun hij => (mem_sdiff.mp hi).2 (hm hij))
        simp only [ite_eq_left hm, weight, hg, prod_const]
      · obtain ⟨i, hij, him⟩ := Finset.not_subset.mp hm
        have hz : (∏ i ∈ I \ M, g i) = 0 :=
          Finset.prod_eq_zero (f:=g) (mem_sdiff.mpr ⟨h hij, him⟩) (ite_eq_left hij)
        rw [ite_eq_right hm, hz, mul_zero]
    _ = ∏ i ∈ I, (p + g i) := (Finset.prod_add (fun _ => p) g I).symm
    _ = ∏ i ∈ I, (if i ∈ J then p else 1) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ J <;> simp [g, hi]
    _ = p ^ J.card := by
      rw [Finset.prod_ite_mem I J (fun _ => p), inter_eq_right.mpr h, prod_const]

def Visible (S : Finset ℕ) (a : ℕ → ℕ) (M : Finset ℕ) (g : ℕ → ℝ) : Prop :=
  (∀ x ∈ S, |g x| ≤ 1) ∧ ∀ x ∈ S, ∀ y ∈ S, a x = a y →
    (∀ i ∈ M, U^[i] x % 2 = U^[i] y % 2) → g x = g y

/-- The padded transcript of a deterministic parity-query tree.
The free side information a may include both the row and the odd count. -/
def Policy (S I : Finset ℕ) (a : ℕ → ℕ) (D : ℕ) (reads : ℕ → Finset ℕ)
    (g : ℕ → ℝ) : Prop :=
  (∀ x ∈ S, |g x| ≤ 1) ∧ (∀ x ∈ S, reads x ⊆ I ∧ (reads x).card = D) ∧
    ∀ x ∈ S, ∀ y ∈ S, a x = a y →
    (∀ i ∈ reads x, U^[i] x % 2 = U^[i] y % 2) → reads y = reads x ∧ g y = g x

theorem masked (h : Policy S I a D reads g) (M : Finset ℕ) :
    Visible S a M (fun x => if reads x ⊆ M then g x else 0) := by
  constructor
  · intro x hx
    dsimp only
    split
    · exact h.1 x hx
    · simp
  intro x hx y hy ha he
  dsimp only
  by_cases hxm : reads x ⊆ M
  · obtain ⟨hr,hg⟩ := h.2.2 x hx y hy ha (fun i hi => he i (hxm hi))
    rw [hr, hg]
  have hym : ¬reads y ⊆ M := by
    intro hm
    obtain ⟨hr,_⟩ := h.2.2 y hy x hx ha.symm (fun i hi => (he i (hm hi)).symm)
    exact hxm (hr.symm ▸ hm)
  rw [ite_eq_right hxm, ite_eq_right hym]

theorem transfer (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Policy S I a D reads g)
    (bound : ∀ M ∈ I.powerset, ∀ t, Visible S a M t → |∑ x ∈ S, R x * t x| ≤ E M) :
    p ^ D * |∑ x ∈ S, R x * g x| ≤ ∑ M ∈ I.powerset, weight p I M * E M := by
  let t (M : Finset ℕ) (x : ℕ) := if reads x ⊆ M then g x else 0
  have eq : p ^ D * (∑ x ∈ S, R x * g x) =
      ∑ M ∈ I.powerset, weight p I M * (∑ x ∈ S, R x * t M x) := by
    simp only [Finset.mul_sum]
    rw [sum_comm (s := I.powerset)]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hI, hD⟩ := h.2.1 x hx
    rw [← hD, ← survives hI p, Finset.sum_mul]
    refine sum_congr rfl fun M _ => ?_
    by_cases hm : reads x ⊆ M <;> simp [t, hm]
  rw [← abs_of_nonneg (pow_nonneg hp D), ← abs_mul, eq]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun M hm => ?_
  have hw : 0 ≤ weight p I M := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (bound M hm (t M) (masked h M)) hw

/-- Uniform comparison of the two losses with the irreducible
squared loss restored. Here G is the proposed conditional mean. -/
theorem risk {f G : ℕ → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Policy S I a D reads g)
    (center : (∑ x ∈ S, (f x - G x) * G x) = 0)
    (bound : ∀ M ∈ I.powerset, ∀ t, Visible S a M t →
      |∑ x ∈ S, (f x - G x) * t x| ≤ E M) :
    p ^ D * |(∑ x ∈ S, (f x - g x)^2) - (∑ x ∈ S, (G x - g x)^2) -
      (∑ x ∈ S, (f x - G x)^2)| ≤ 2 * ∑ M ∈ I.powerset, weight p I M * E M := by
  have diff : (∑ x ∈ S, (f x - g x)^2) - (∑ x ∈ S, (G x - g x)^2) -
      (∑ x ∈ S, (f x - G x)^2) =
      2 * (∑ x ∈ S, (f x - G x) * G x) - 2 * (∑ x ∈ S, (f x - G x) * g x) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [diff, center, mul_zero, zero_sub, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (transfer (R := fun x => f x - G x) hp hp' h bound)
    (by norm_num)

/-- Energy accounted for by the visible supports. The weights can be
taken from any orthogonal family with a fixed-mask Bessel estimate. -/
theorem mix (B : Finset (Finset ℕ)) (hB : ∀ J ∈ B, J ⊆ I)
    (w : Finset ℕ → ℝ) (p : ℝ) :
    (∑ M ∈ I.powerset, weight p I M * ∑ J ∈ B, if J ⊆ M then w J else 0) =
      ∑ J ∈ B, p ^ J.card * w J := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun J hJ => ?_
  rw [← survives (hB J hJ) p, Finset.sum_mul]
  refine sum_congr rfl fun M _ => ?_
  by_cases hm : J ⊆ M <;> simp [hm]

theorem low (hp : 0 ≤ p) (hp' : p ≤ 1) (B : Finset (Finset ℕ))
    (hB : ∀ J ∈ B, J ⊆ I) (w : Finset ℕ → ℝ) (hw : ∀ J ∈ B, 0 ≤ w J)
    (bound : ∀ M ∈ I.powerset, (∑ J ∈ B, if J ⊆ M then w J else 0) ≤ E M) :
    p ^ D * (∑ J ∈ B with J.card ≤ D, w J) ≤
      ∑ M ∈ I.powerset, weight p I M * E M := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ J ∈ B with J.card ≤ D, p ^ J.card * w J := by
      refine sum_le_sum fun J hJ => ?_
      obtain ⟨h1,h2⟩ := mem_filter.mp hJ
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hp' h2) (hw J h1)
    _ ≤ ∑ J ∈ B, p ^ J.card * w J :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun J hJ _ => mul_nonneg (pow_nonneg hp _) (hw J hJ))
    _ ≤ _ := by
      rw [← mix B hB w p]
      refine sum_le_sum fun M hM => mul_le_mul_of_nonneg_left (bound M hM) ?_
      exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

/-- Splitting a ternary row into contiguous subrows keeps the initial
high digits fixed. No independence assumption is needed. -/
theorem block (f : ℕ → ℝ) (u m q : ℕ) :
    (∑ i ∈ range (3^m), ∑ z ∈ range (3^q), f ((u * 3^m + i) * 3^q + z)) =
      ∑ z ∈ range (3^(m+q)), f (u * 3^(m+q) + z) := by
  rw [pow_add]
  generalize 3^m = b
  have splitRows (b c : ℕ) :
      (∑ i ∈ range b, ∑ z ∈ range (3^q), f ((c + i) * 3^q + z)) =
        ∑ z ∈ range (b * 3^q), f (c * 3^q + z) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]
      simp only [Nat.add_mul, Nat.add_assoc]
  have hs := splitRows b (u*b)
  rwa [Nat.mul_assoc] at hs

end

#check weight
#check survives
#check Visible
#check Policy
#check masked
#check transfer
#check risk
#check mix
#check low
#check block

#print axioms weight
#print axioms survives
#print axioms Visible
#print axioms Policy
#print axioms masked
#print axioms transfer
#print axioms risk
#print axioms mix
#print axioms low
#print axioms block

end ParityCostExternal
