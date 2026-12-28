import FromCeiling
import FromResolution

namespace TributariesExternal
open Divergence Synthesis VisitsExternal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

variable {S D : Finset ℕ} {x w z n k m L : ℕ} {r : ℝ}

/-- The entire forward closure, with no choice of a finite horizon. -/
def Grove (S : Finset ℕ) : Set ℕ := {w | ∃ a ∈ S, ∃ j : ℕ, U^[j] a = w}

/-- Merging and periodic trajectories are allowed. -/
theorem loss (hD : ∀ z ∈ D, z ∈ Grove S) (k : ℕ) :
    #D ≤ k * #S + #(D.image (U^[k])) := by
  induction k generalizing D with
  | zero => simp [Function.iterate_zero]
  | succ k ih =>
    let A := S ∪ D.image U
    obtain ⟨R,hr,off⟩ := TollExternal.budget U A D
      (fun w hw => mem_union_right _ (mem_image_of_mem _ hw))
    have re : R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨a,ha,j,h⟩ := hD _ (off w hw).1
      exact (off w hw).2 a (mem_union_left _ ha) j h
    rw [re,card_empty,add_zero] at hr
    have h₁ := hr.trans (card_union_le S (D.image U))
    have h₂ := ih (D:=D.image U) (by
      intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨a,ha,j,h⟩ := hD b hb
      exact ⟨a,ha,j+1,by rw [Function.iterate_succ_apply',h]⟩)
    rw [image_image,← Function.iterate_succ] at h₂
    change #(D.image U) ≤ k*#S + #(D.image (U^[k+1])) at h₂
    rw [Nat.succ_mul]
    omega

/-- Image estimate on a block of length L·2^n, with an arbitrary shift. -/
theorem blocks : ∃ C : ℝ, 0 < C ∧ ∀ n M t L : ℕ, Bits.shortTime n ≤ t →
    (↑((Ico M (M+L*2^n)).image (U^[t])).card : ℝ) ≤ L * (C*Bits.baseRate^n) := by
  obtain ⟨C,hc,g⟩ := Bits.all_clocks CollatzExternal.abc_input
  refine ⟨C,hc,?_⟩
  intro n M t L ht
  induction L with
  | zero => simp
  | succ L ih =>
    let J := M + L*2^n
    have split : Ico M (M+(L+1)*2^n) = Ico M J ∪ Ico J (J+2^n) := by
      rw [Nat.add_mul,one_mul,← Nat.add_assoc]
      exact (Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
    rw [split,image_union,Nat.cast_succ,add_mul,one_mul]
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add ih (g n J t ht).2.1

/-- A first entrance is counted at time zero when appropriate. -/
def Port (S : Finset ℕ) (x w : ℕ) : Prop :=
  w ∈ Grove S ∧ ∃ i : ℕ, U^[i] x = w ∧ ∀ j < i, U^[j] x ∉ Grove S

theorem unique (a : Port S x w) (b : Port S x z) : w = z := by
  obtain ⟨wh,i,hi,ai⟩ := a
  obtain ⟨zh,j,hj,bj⟩ := b
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (bj i lt (hi.symm ▸ wh)).elim
  · subst j
    exact hi.symm.trans hj
  · exact (ai j gt (hj.symm ▸ zh)).elim

/-- The first tilted minimum on the finite segment up to contact.
The minimum may occur at either endpoint. -/
theorem place (hr : 0 < r) (p : Port S x w) :
    ∃ z, Arrive r x z ∧ Port S z w ∧
      ∀ k : ℕ, U^[k] z ∈ Grove S ∨ (z:ℝ) ≤ r^k * (U^[k] z : ℝ) := by
  obtain ⟨hw,i,hi,pre⟩ := p
  let f (j : ℕ) := r^j * (U^[j] x : ℝ)
  obtain ⟨s,hs,small⟩ := exists_min_image (range (i+1))
    (fun j => toLex (f j, j)) (nonempty_range_iff.mpr (by omega))
  have le : s ≤ i := Nat.le_of_lt_succ (mem_range.mp hs)
  have choice (j : ℕ) (hj : j ≤ i) : f s < f j ∨ f s = f j ∧ s ≤ j := by
    exact Prod.Lex.le_iff.mp (small j (mem_range.mpr (Nat.lt_succ_of_le hj)))
  refine ⟨U^[s] x,⟨s,rfl,fun j hj => ?_⟩,⟨hw,i-s,?_,?_⟩,?_⟩
  · exact (choice j (by omega)).resolve_right fun h => hj.not_ge h.2
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel le,hi]
  · intro j hj
    rw [← Function.iterate_add_apply]
    exact pre _ (by omega)
  intro k
  rw [← Function.iterate_add_apply]
  by_cases h : k+s ≤ i
  · have hf : f s ≤ f (k+s) := (choice _ h).elim le_of_lt (fun h => h.1.le)
    unfold f at hf
    rw [Nat.add_comm k s,pow_add,mul_assoc] at hf
    rw [Nat.add_comm k s]
    exact Or.inr (le_of_mul_le_mul_left hf (pow_pos hr _))
  left
  obtain ⟨a,ha,j,hj⟩ := hw
  refine ⟨a,ha,(k+s-i)+j,?_⟩
  rw [Function.iterate_add_apply,hj,← hi,← Function.iterate_add_apply,
    Nat.sub_add_cancel (by omega)]

/-- Cut sites on one shell, including the part that has already entered.
Use the marked image at a common late clock, on the original interval. -/
theorem shell :
    ∃ C : ℝ, 0 < C ∧ ∀ (S D : Finset ℕ) (r : ℝ) (m k n L : ℕ),
    1 ≤ r → r ≤ 1.045 → k ≤ m → 2^m ≤ L*2^n →
    (∀ z ∈ D, 2^m ≤ z ∧ z < 2^(m+1)) →
    (∀ z ∈ D, U^[k] z ∈ Grove S ∨ (z:ℝ) ≤ r^k * (U^[k] z : ℝ)) →
    (∑ z ∈ D, (1:ℝ)/z) ≤
      4^k * (Bits.shortTime n * (#S:ℝ) + L*(C*Bits.baseRate^n)) / 2^m +
        2 * 0.989^k := by
  obtain ⟨C,hc,g⟩ := blocks
  refine ⟨C,hc,?_⟩
  intro S D r m k n L hr hr' km room band either
  let p := fun z => U^[k] z ∈ Grove S
  let A := D.filter p
  let B := D.filter fun z => ¬ p z
  let I := Ico (2^m) (2^m+L*2^n)
  let t := Bits.shortTime n
  have sub : A ⊆ I := by
    intro z hz
    obtain ⟨lo,hi⟩ := band z (mem_filter.mp hz).1
    rw [pow_succ] at hi
    exact mem_Ico.mpr ⟨lo,by omega⟩
  have inc : (A.image (U^[k])).image (U^[t]) ⊆ I.image (U^[t+k]) := by
    rw [image_image,Function.iterate_add]
    exact image_mono _ sub
  have cap : (#(A.image (U^[k])):ℝ) ≤ t * (#S:ℝ) + L*(C*Bits.baseRate^n) := by
    have ub := loss (S:=S) (D:=A.image (U^[k])) (by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hz).2) t
    refine le_trans (Nat.cast_le.mpr ub) ?_
    rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add le_rfl ((Nat.cast_le.mpr (card_le_card inc)).trans
      (g n (2^m) (t+k) L (Nat.le_add_right _ _)))
  rw [← sum_filter_add_sum_filter_not D p]
  apply add_le_add
  · have aux : ∀ z ∈ A, Room 2 m k z := by
      intro z hz
      obtain ⟨lo,hi⟩ := band z (mem_filter.mp hz).1
      refine ⟨lo.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)),
        hi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)),
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans lo,?_⟩
      have e : z ≤ 2^(k/16) * U^[k/16] z := by
        rw [raw_aggregate_identity]
        exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_add_right _ _)
      exact_mod_cast e
    refine (VisitsExternal.short (A:=A.image (U^[k]))
      (fun z hz => mem_image_of_mem _ hz) aux).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by positivity))
      (by positivity)
  have bd (z : ℕ) (hz : z ∈ B) := band z (mem_filter.mp hz).1
  have cnt := VisitsExternal.deviation (u:=1.733) (q:=0.989) (r:=r) bd km
    (fun z hz => (either _ (mem_filter.mp hz).1).resolve_left (mem_filter.mp hz).2)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  change (∑ z ∈ B, (1:ℝ)/z) ≤ _
  calc
    _ ≤ ∑ _z ∈ B, (1:ℝ)/2^m := by
      apply sum_le_sum
      intro z hz
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (bd z hz).1)
    _ = (#B:ℝ)*(1/2^m) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*2^m*0.989^k)*(1/2^m) := mul_le_mul_of_nonneg_right cnt (by positivity)
    _ = _ := by field_simp

/-- Each port chooses its own sampling limit; no common cutoff is required.
Nonnegative weights can majorize a function of the smallest source. -/
theorem gather (S W : Finset ℕ) (X : ℕ → ℕ) (b f : ℕ → ℝ) {C : ℝ}
    (hr : 0 < r) (hc : 0 ≤ C) (positive : ∀ w ∈ W, 0 < X w)
    (price : ∀ w ∈ W, Price r C (X w)) (nonneg : ∀ w ∈ W, 0 ≤ b w)
    (major : ∀ w ∈ W, ∀ z, 0 < z → Port S z w → b w ≤ f z) :
    ∃ D : Finset ℕ, (∀ z ∈ D, 0 < z ∧ (∃ w ∈ W, Port S z w) ∧
      ∀ k : ℕ, U^[k] z ∈ Grove S ∨ (z:ℝ) ≤ r^k * (U^[k] z : ℝ)) ∧
      (∑ w ∈ W, (↑(((Icc 1 (X w)).filter fun x => Port S x w).card) : ℝ)
        * b w / X w) ≤ C * (∑ z ∈ D, f z / z) := by
  let A (w : ℕ) := (Icc 1 (X w)).filter fun x => Port S x w
  have find (w x : ℕ) (hx : x ∈ A w) := place hr (mem_filter.mp hx).2
  choose! g hg using find
  let Z (w : ℕ) := (A w).image (g w)
  have info (w z : ℕ) (hz : z ∈ Z w) :
      0 < z ∧ Port S z w ∧ ∀ k : ℕ, U^[k] z ∈ Grove S ∨ (z:ℝ) ≤ r^k * (U^[k] z : ℝ) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨i,hi,_⟩,rest⟩ := hg w x hx
    exact ⟨hi ▸ raw_pos (mem_Icc.mp (mem_filter.mp hx).1).1 i,rest⟩
  have dis : (W : Set ℕ).PairwiseDisjoint Z := by
    intro w hw v hv ne
    exact disjoint_left.mpr fun z hz he => ne
      (unique (info w z hz).2.1 (info v z he).2.1)
  refine ⟨W.biUnion Z,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,hz⟩ := mem_biUnion.mp hz
    obtain ⟨p,a,t⟩ := info w z hz
    exact ⟨p,⟨w,hw,a⟩,t⟩
  rw [sum_biUnion dis,mul_sum]
  refine sum_le_sum fun w hw => ?_
  have po : (0:ℝ) < X w := by exact_mod_cast positive w hw
  have aux := ResolutionExternal.push (S:=A w) (filter_subset _ _) (g w)
    (fun x hx => (hg w x hx).1) (fun _ => b w) (fun _ => C)
    (fun _ _ => nonneg w hw) (fun z hz => price w hw z (info w z hz).1)
  rw [sum_const,nsmul_eq_mul] at aux
  rw [div_le_iff₀ po,mul_comm _ (↑(X w) : ℝ)]
  refine aux.trans (mul_le_mul_of_nonneg_left ?_ po.le)
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (major w hw z (info w z hz).1 (info w z hz).2.1) hc)
    (by positivity)

end

#check Grove
#check loss
#check blocks
#check Port
#check unique
#check place
#check shell
#check gather

#print axioms Grove
#print axioms loss
#print axioms blocks
#print axioms Port
#print axioms unique
#print axioms place
#print axioms shell
#print axioms gather

end TributariesExternal
