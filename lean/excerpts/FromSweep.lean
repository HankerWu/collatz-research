import FromCuts
import Synthesis.TraceRanks

/- Local order reversals in a prescribed odd window and an arithmetic
   restriction at a position of that window. -/
namespace SweepExternal
open Divergence Review Synthesis Synthesis.Turn RanksExternal
open scoped Classical
variable {z p i j n g k d x y m : ℕ}

/-- Every closed sequence rising in its first step has an edge whose
    endpoints lie on the opposite sides of the first two levels. -/
theorem turn (f : ℕ → ℚ) (hg : 1 < g) (he : f g = f 0) (h : f 0 < f 1) :
    ∃ j, 0 < j ∧ j < g ∧ f 0 < f j ∧ f (j+1) < f 1 := by
  obtain ⟨j,hj,h₁,h₂⟩ := boundary (fun t => f 0 < f t) (by rw [he]) hg
    (by omega : 0 < g) h (lt_irrefl _)
  exact ⟨j,Nat.pos_of_ne_zero (by rintro rfl; exact lt_irrefl _ h₁),hj,h₁,
    (le_of_not_gt h₂).trans_lt h⟩

/-- A tie would persist, so an order reversal in a given interval
    must include a strict one-step reversal there. -/
theorem reverse_step (ho : Odd z) (hp : LeastReturn z p)
    (h₁ : weight z p i < weight z p j)
    (h₂ : weight z p (j+n) < weight z p (i+n)) :
    ∃ t < n, weight z p (i+t) < weight z p (j+t) ∧
      weight z p (j+t+1) < weight z p (i+t+1) := by
  by_contra! bad
  have go (t : ℕ) (ht : t ≤ n) : weight z p (i+t) ≤ weight z p (j+t) := by
    induction t with
    | zero => exact h₁.le
    | succ t ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc]
      rcases (ih (by omega)).eq_or_lt with he|hl
      · have e := faithful ho hp he
        have a := CutsExternal.balance z p (i+t)
        rw [e,he,← CutsExternal.balance] at a
        have b := orbit_pos ho (j+t)
        exact (mul_right_cancel₀ (by positivity) a).le
      exact bad t ht hl
  exact h₂.not_ge (go n le_rfl)

/-- The second point is an actual iterate a positive multiple of n
    steps later. The integer exponent records its exact clock. -/
def Pair (p k n g x y : ℕ) : Prop :=
  ∃ j, 0 < j ∧ j < g ∧ y = orbit x (n*j) ∧
    ∃ m, k*(n*j) = S x (n*j)*p + m ∧ Between p k m x y

theorem pair_before (ho : Odd z) (hp : LeastReturn z p)
    (hj : 0 < j) (hg : j < g)
    (h₁ : weight z p i < weight z p (i+n*j))
    (h₂ : weight z p (i+n*j+n) < weight z p (i+n)) :
    ∃ t < n, Pair p (S z p) n g (orbit z (i+t)) (orbit z (i+n*j+t)) := by
  obtain ⟨t,ht,ha,hb⟩ := reverse_step ho hp h₁ h₂
  rw [Nat.add_right_comm i] at ha hb
  rw [Nat.add_right_comm (i+t)] at hb
  have h := (RanksExternal.compare z p (i+t+1) (n*j)).2.mp hb
  rw [orbit_succ] at h
  refine ⟨t,ht,j,hj,hg,?_,?_⟩
  · rw [Nat.add_right_comm i,orbit_add z (i+t)]
  rw [Nat.add_right_comm i,orbit_add z (i+t)]
  exact separate ((RanksExternal.compare z p (i+t) (n*j)).1.mp ha) h

/-- Fix the starting index in advance. An upward comparison forces the
    smaller endpoint in the window, a downward one the larger endpoint. -/
theorem window (ho : Odd z) (hp : LeastReturn z p) (i : ℕ)
    (hn : 0 < n) (hl : n < p) (hg : 1 < g) (hc : p ∣ n*g) :
    ∃ t < n, ∃ u : ℕ,
      (weight z p i < weight z p (i+n) ∧
        Pair p (S z p) n g (orbit z (i+t)) (orbit z u)) ∨
      (weight z p (i+n) < weight z p i ∧
        Pair p (S z p) n g (orbit z u) (orbit z (i+t))) := by
  let W := weight z p
  have hw (a : ℕ) : W (a+n*g) = W a := by
    obtain ⟨b,hb⟩ := hc
    have hper : Function.Periodic W p :=
      fun t => (congrArg W (add_comm t p)).trans (periodic hp t)
    rw [hb,mul_comm p b]
    simpa only [Nat.cast_id] using hper.nat_mul b a
  have hx (a : ℕ) : orbit z (a+n*g) = orbit z a := faithful ho hp (hw a)
  have he : W i ≠ W (i+n) := by
    intro h
    exact (hp.shift i).2.2 n hn hl (by rw [← orbit_add]; exact (faithful ho hp h).symm)
  rcases lt_or_gt_of_ne he with h|h
  · obtain ⟨j,hj,hj',ha,hb⟩ := turn (fun a => W (i+n*a)) hg (by simp [hw]) (by simpa using h)
    simp only [mul_zero,add_zero,mul_one,mul_add,← add_assoc] at ha hb
    obtain ⟨t,ht,hh⟩ := pair_before ho hp hj hj' ha hb
    exact ⟨t,ht,i+n*j+t,.inl ⟨h,hh⟩⟩
  obtain ⟨j,hj,hj',ha,hb⟩ := turn (fun a => -W (i+n*a)) hg (by simp [hw]) (by simpa using h)
  simp only [neg_lt_neg_iff,mul_zero,add_zero,mul_one,mul_add,← add_assoc] at ha hb
  have hjg : i+n*j+n*(g-j) = i+n*g := by
    rw [add_assoc,← mul_add,Nat.add_sub_of_le hj'.le]
  obtain ⟨t,ht,hh⟩ := pair_before ho hp (show 0 < g-j by omega) (by omega : g-j < g)
    (i:=i+n*j) (n:=n) (by rw [hjg]; exact ha.trans_eq (hw i).symm)
    (by rw [hjg,Nat.add_right_comm i]; exact (hw (i+n)).trans_lt hb)
  rw [hjg,Nat.add_right_comm i (n*g),hx] at hh
  exact ⟨t,ht,i+n*j+t,.inr ⟨h,hh⟩⟩

/-- A clock divisible by p makes the edge label divisible by p.
    Remove this power directly from the two strict edge inequalities. -/
theorem integral (hp : 0 < p) (hc : p ∣ k*n) (hy : Odd y)
    (h : Pair p k n g x y) :
    ∃ r D : ℕ, 3 ≤ r ∧ Odd D ∧ y = 2^r*x+D ∧ 3*D+1 < 2^r := by
  obtain ⟨j,_,_,_,m,hm,_,_,_,h₁,h₂⟩ := h
  have hd : p ∣ m := by
    apply (Nat.dvd_add_right (dvd_mul_left p (S x (n*j)))).mp
    rw [← hm,← mul_assoc]
    exact dvd_mul_of_dvd_left hc _
  obtain ⟨r,hr⟩ := hd
  rw [hr,mul_comm p r,pow_mul,← mul_pow] at h₁ h₂
  have ha := (Nat.pow_lt_pow_iff_left hp.ne').mp h₂
  have hb := (Nat.pow_lt_pow_iff_left hp.ne').mp h₁
  obtain ⟨b,D,he,hh⟩ := (cross_pair (a:=0) (b:=r) (y:=x) hy).mp
    (by simpa only [pow_zero,one_mul] using And.intro ha hb)
  exact ⟨b,D,hh⟩

/-- The first two odd successors of a high endpoint do not require a phase condition. -/
theorem follow (hx : Odd x) (he : y = 8*x+1) :
    T y = 6*x+1 ∧ T (T y) = 9*x+2 := by
  have ht : T y = 6*x+1 := by
    apply odd_scale_eq (a:=a y) (b:=2) (odd_T _) (by rw [Nat.odd_iff]; omega)
    rw [two_pow_a_mul_T,he]
    ring
  refine ⟨ht,?_⟩
  apply odd_scale_eq (a:=a (T y)) (b:=1) (odd_T _)
    (by have := Nat.odd_iff.mp hx; rw [Nat.odd_iff]; omega)
  rw [two_pow_a_mul_T,ht]
  ring

/-- Either a true jump through a factor of sixteen, or a rigid pair
    with an even higher point two odd steps later. -/
theorem peak (hp : 0 < p) (hc : p ∣ k*n) (hx : Odd x) (hy : Odd y)
    (h : Pair p k n g x y) :
    16*x < y ∨ (y = 8*x+1 ∧ T y = 6*x+1 ∧ T (T y) = 9*x+2) := by
  obtain ⟨r,D,hr,hD,he,hs⟩ := integral hp hc hy h
  rcases hr.eq_or_lt with heq|hl
  · subst r
    have := exit_slack (by decide : 3 ≤ 3) hD hs
    norm_num at this he
    have := hD.pos
    have hy' : y = 8*x+1 := by omega
    exact .inr ⟨hy',follow hx hy'⟩
  have h₁ := Nat.mul_le_mul_right x (Nat.pow_le_pow_right
    (by decide : 0 < (2:ℕ)) (show 4 ≤ r from hl))
  norm_num at h₁
  left
  have := hD.pos
  omega

/-- A lower member of the rigid pair cannot be 1 modulo four if
    its successor stays above m and the other track stays below 16m. -/
theorem lower_step (hx : Odd x) (hx' : m ≤ T x)
    (hy : T (9*x+2) ≤ 16*m) : x%4=3 := by
  have ho := Nat.odd_iff.mp hx
  by_contra! h
  have hu : 4*T x ≤ 3*x+1 := by
    rw [← two_pow_a_mul_T]
    apply Nat.mul_le_mul_right
    by_cases ha : 2 ≤ a x
    · exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
    have hh := two_pow_a_mul_T x
    have ht := Nat.odd_iff.mp (odd_T x)
    interval_cases a x <;> norm_num at hh <;> omega
  have ht : T (9*x+2) = (27*x+7)/2 := by
    apply odd_scale_eq (a:=a (9*x+2)) (b:=1) (odd_T _) (by rw [Nat.odd_iff]; omega)
    rw [two_pow_a_mul_T,pow_one]
    omega
  omega

/-- The preceding odd step at the upper member is forced. -/
theorem residue {v : ℕ} (hx : x%4 = 3) (hu : 0 < x%3) (hw : 0 < v%3)
    (hy : T v = 8*x+1) (hv : v ≤ 16*x) :
    3*v = 16*x+1 ∧ (x%36 = 11 ∨ x%36 = 35) := by
  have hh := two_pow_a_mul_T v
  rw [hy] at hh
  have ha : a v < 3 := by
    by_contra! h
    have h₀ := Nat.mul_le_mul_right (8*x+1) (Nat.pow_le_pow_right
      (by decide : 0 < (2:ℕ)) h)
    rw [hh] at h₀
    norm_num at h₀
    omega
  have hx' : 0 < (8*x+1)%3 := by
    have h := Finset.mem_Icc.mp (TraceBudget.orbit_three v (by decide : 0 < 1))
    change 1 ≤ T v%3 ∧ _ at h
    rw [hy] at h
    exact h.1
  interval_cases a v <;> norm_num at hh <;> omega

/-- For an actual cycle in [m,16m] every such pair satisfies two
    simultaneous residue constraints and has a prescribed continuation. -/
def Linked (x y : ℕ) : Prop :=
  y = 8*x+1 ∧ (x%36 = 11 ∨ x%36 = 35) ∧ (y%288 = 89 ∨ y%288 = 281) ∧
    T y = 6*x+1 ∧ T (T y) = 9*x+2

/-- Any actual pair on the bounded orbit has these residues, at arbitrary indices. -/
theorem actual (ho : Odd z) (hp : LeastReturn z p)
    (hs : ∀ i, m ≤ orbit z i ∧ orbit z i ≤ 16*m)
    (he : orbit z j = 8*orbit z i+1) :
    Linked (orbit z i) (orbit z j) := by
  have h₁ := (hs i).1
  obtain ⟨ht,ht'⟩ := follow (odd_orbit ho i) he
  have hu := (hs (i+1)).1
  rw [orbit_succ] at hu
  have hv := (hs (j+1+1+1)).2
  rw [orbit_succ,orbit_succ,orbit_succ,ht'] at hv
  have hl := lower_step (odd_orbit ho i) hu hv
  have unit (a : ℕ) : 0 < orbit z a%3 := by
    have hh := TraceBudget.orbit_three (orbit z a) hp.1
    rw [(hp.shift a).2.1] at hh
    exact (Finset.mem_Icc.mp hh).1
  let b := j+p-1
  have hb : T (orbit z b) = 8*orbit z i+1 := by
    rw [← orbit_succ,show b+1 = j+p by have := hp.1; unfold b; omega,orbit_add,
      (hp.shift j).2.1,he]
  have hh := (residue hl (unit i) (unit b) hb
    (le_trans (hs b).2 (Nat.mul_le_mul_left _ h₁))).2
  exact ⟨he,hh,by omega,ht,ht'⟩

theorem narrow (ho : Odd z) (hp : LeastReturn z p)
    (hs : ∀ i, m ≤ orbit z i ∧ orbit z i ≤ 16*m)
    (hc : p ∣ S z p*n)
    (h : Pair p (S z p) n g (orbit z i) (orbit z j)) :
    Linked (orbit z i) (orbit z j) := by
  have h₁ := (hs i).1
  have h₂ := (hs j).2
  rcases peak hp.1 hc (odd_orbit ho i) (odd_orbit ho j) h with hf|⟨he,_⟩
  · omega
  exact actual ho hp hs he

/-- At the exact reduced denominator q, every q-window contains an
    endpoint, with the direction forced by the initial comparison. -/
theorem every (ho : Odd z) (hz : 1 < z) (hp : LeastReturn z p)
    (hg : 1 < rankMultiplicity p) (i : ℕ) :
    let q := rankSize p
    ∃ t < q, ∃ u : ℕ,
      (weight z p i < weight z p (i+q) ∧
        Pair p (S z p) q (rankMultiplicity p) (orbit z (i+t)) (orbit z u) ∧
        8*orbit z (i+t) < orbit z u ∧
        (∀ m, (∀ a, m ≤ orbit z a ∧ orbit z a ≤ 16*m) → Linked (orbit z (i+t)) (orbit z u))) ∨
      (weight z p (i+q) < weight z p i ∧
        Pair p (S z p) q (rankMultiplicity p) (orbit z u) (orbit z (i+t)) ∧
        8*orbit z u < orbit z (i+t) ∧
        (∀ m, (∀ a, m ≤ orbit z a ∧ orbit z a ≤ 16*m) → Linked (orbit z u) (orbit z (i+t)))) := by
  have hq := rankSize_pos hp.1
  have hl : rankSize p < p :=
    by simpa only [mul_one,Synthesis.rank_product] using Nat.mul_lt_mul_of_pos_left hg hq
  have hc : p ∣ S z p * rankSize p := by
    rw [(primitive_global ho hz hp.1 hp.2.1 hp.2.2).1,← stride_product p,
      mul_assoc,mul_comm (rankMultiplicity p),Synthesis.rank_product]
    exact dvd_mul_left _ _
  have large (s v : ℕ) (h : Pair p (S z p) (rankSize p) (rankMultiplicity p)
      (orbit z s) (orbit z v)) : 8*orbit z s < orbit z v := by
    rcases peak hp.1 hc (odd_orbit ho s) (odd_orbit ho v) h with h|⟨h,_⟩ <;> omega
  obtain ⟨t,ht,u,⟨hw,h⟩|⟨hw,h⟩⟩ := window ho hp i hq hl hg (dvd_of_eq (Synthesis.rank_product p).symm)
  · exact ⟨t,ht,u,.inl ⟨hw,h,large _ _ h,fun _ hs => narrow ho hp hs hc h⟩⟩
  exact ⟨t,ht,u,.inr ⟨hw,h,large _ _ h,fun _ hs => narrow ho hp hs hc h⟩⟩

#print axioms turn
#print axioms reverse_step
#print axioms pair_before
#print axioms window
#print axioms integral
#print axioms follow
#print axioms peak
#print axioms lower_step
#print axioms residue
#print axioms actual
#print axioms narrow
#print axioms every
end SweepExternal

#check SweepExternal.turn
#check SweepExternal.reverse_step
#check SweepExternal.pair_before
#check SweepExternal.window
#check SweepExternal.integral
#check SweepExternal.follow
#check SweepExternal.peak
#check SweepExternal.lower_step
#check SweepExternal.residue
#check SweepExternal.actual
#check SweepExternal.narrow
#check SweepExternal.every
