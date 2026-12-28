import FromComb
import Synthesis.DialPower

namespace OverpassExternal
open Divergence Synthesis Review Synthesis.Route Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {a b c d j t w x y k : ℕ}

/-- Starting at terminal residual 3, take a inverse even steps and j inverse odd steps. -/
def level (a j : ℕ) : ℝ := (4 * 2^a - 1) * (2/3)^j

theorem stop (ha : 3 ≤ a) :
    ∃ b, 0 < b ∧ level a b ≤ 5 ∧ 10/3 < level a b ∧ ∀ j < b, 5 < level a j := by
  have h : (8:ℝ) ≤ 2^a := by
    exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num) ha)
  have ex : ∃ b, level a b ≤ 5 := by
    obtain ⟨n,l⟩ := exists_pow_lt_of_lt_one
      (show (0:ℝ) < 5 / (4 * 2^a - 1) by exact div_pos (by norm_num) (by linarith))
      (show (2:ℝ)/3 < 1 by norm_num)
    exact ⟨n,by unfold level;rw [mul_comm]; exact ((lt_div_iff₀ (by linarith)).mp l).le⟩
  let b := Nat.find ex
  have le : level a b ≤ 5 := Nat.find_spec ex
  have hi (j : ℕ) (l : j < b) : 5 < level a j := lt_of_not_ge (Nat.find_min ex l)
  have pos : 0 < b := by
    by_contra! f
    rw [show b = 0 by omega,level,pow_zero,mul_one] at le
    linarith
  refine ⟨b,pos,le,?_,hi⟩
  have m := hi (b-1) (by omega)
  have e : level a b = level a (b-1) * (2/3) := by
    conv => lhs; rw [show b = b-1+1 by omega]
    rw [level,level,pow_succ,mul_assoc]
  linarith

/-- One true inverse excursion. The arithmetic equation records the odd run,
and strict inequalities hold at all internal points on the way back. -/
def Pass (w a x : ℕ) : Prop :=
  3 ≤ a ∧ ∃ b, 0 < b ∧ 3^b*(x+1) = 2^b*(2^a*w+1) ∧
    U^[b+a] x = w ∧
    Charge.q x (b+a) * (w+4) ≤ (x:ℝ)+6 ∧
    ∀ j, 0 < j → j < b+a →
      (U^[j] x:ℝ)+6 < Charge.q (U^[j] x) (b+a-j) * (w+4)

/-- Arbitrarily many admissible lengths for a single ternary cylinder. -/
theorem stack (T k : ℕ) :
    ∃ A M, ∀ w : ℕ, 3^(M+1) ∣ 2^A*w+1 →
      ∃ S : Finset ℕ, #S = k ∧ ∀ a ∈ S, T ≤ a ∧ 3 ≤ a ∧ a ≤ A ∧
        ∃ b, 0 < b ∧ 3^(b+1) ∣ 2^a*w+1 ∧ level a b ≤ 5 ∧
          10/3 < level a b ∧ ∀ j < b, 5 < level a j := by
  induction k with
  | zero => exact ⟨0,0,fun _ _ => ⟨∅,rfl,by simp⟩⟩
  | succ k ih =>
    obtain ⟨A,M,h⟩ := ih
    let a := A + Force.waitSteps M (T+3)
    have step := Force.wait_large M (T+3)
    have ha : 3 ≤ a := by unfold a; omega
    obtain ⟨b,p,l,r,z⟩ := stop ha
    refine ⟨a,M+b,fun w g => ?_⟩
    have old : 3^(M+1) ∣ 2^A*w+1 := by
      have g' : 3^(M+1) ∣ 2^a*w+1 :=
        dvd_trans (pow_dvd_pow 3 (by omega : M+1 ≤ M+b+1)) g
      have e := (((Force.wait_residue M (T+3)).mul_left (2^A)).mul_right w).add_right 1
      rw [← pow_add,mul_one] at e
      exact Nat.modEq_zero_iff_dvd.mp (e.symm.trans (Nat.modEq_zero_iff_dvd.mpr g'))
    obtain ⟨S,c,d⟩ := h w old
    have fresh : a ∉ S := by
      intro m
      have := (d a m).2.2.1
      unfold a at this
      omega
    refine ⟨insert a S,by rw [card_insert_of_notMem fresh,c],?_⟩
    intro x m
    rcases mem_insert.mp m with rfl|m
    · exact ⟨by unfold a;omega,ha,le_rfl,b,p,
        dvd_trans (pow_dvd_pow 3 (by omega : b+1 ≤ M+b+1)) g,l,r,z⟩
    obtain ⟨v,i,j,m⟩ := d x m
    exact ⟨v,i,by unfold a;omega,m⟩

theorem binary (eq : 3^b*(x+1) = 2^b*(2^a*w+1)) : 2^b ∣ x+1 := by
  apply (((by decide : Nat.Coprime 2 3).pow_left b).pow_right b).dvd_of_dvd_mul_left
  rw [eq]; exact dvd_mul_right _ _

/-- Remove any prefix of the odd ascent. -/
theorem cut (eq : 3^b*(x+1) = 2^b*(2^a*w+1)) (hj : j ≤ b) :
    3^(b-j)*(U^[j] x+1) = 2^(b-j)*(2^a*w+1) := by
  have h := binary eq
  have s : 2^j ∣ x+1 := dvd_trans (pow_dvd_pow 2 hj) h
  have c := Reset.full_odd s
  have z := all_odd_affine c
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j)
  rw [mul_left_comm,z,← mul_assoc,← pow_add,Nat.sub_add_cancel hj,
      ← mul_assoc,← pow_add,Nat.add_sub_of_le hj,eq]

/-- Exact clock conversion along the initial odd run. -/
theorem transport
    (eq : 3^b*(x+1) = 2^b*(2^a*w+1)) (cnt : oddCount (b+a) x = b) (hj : j ≤ b) :
    Charge.q (U^[j] x) (b+a-j) * (w+4) =
      (U^[j] x:ℝ)+1+level a (b-j) := by
  have g := cut eq hj
  have o : oddCount (b+a-j) (U^[j] x) = b-j := by
    have ar : oddCount (j+(b+a-j)) x =
        oddCount j x + oddCount (b+a-j) (U^[j] x) := by rw [odd_add]
    have h := binary eq
    rw [show j+(b+a-j)=b+a by omega,cnt,
        Reset.full_odd (dvd_trans (pow_dvd_pow 2 hj) h)] at ar
    omega
  have ge : (3:ℝ)^(b-j)*((U^[j] x:ℝ)+1) = 2^(b-j)*((2:ℝ)^a*w+1) := by
    exact_mod_cast g
  rw [Charge.q,o,show b+a-j=b-j+a by omega,pow_add,level,div_pow]
  field_simp
  linarith only [ge]

/-- A common source determines the height of its first even peak. -/
theorem different (p : 3^b*(x+1) = 2^b*(2^a*w+1))
    (q : 3^d*(x+1) = 2^d*(2^c*w+1))
    (h : 0 < a) (l : 0 < c) (pos : 0 < w) : a = c := by
  have ub {i j r s : ℕ} (e : 3^i*(x+1) = 2^i*(2^r*w+1))
      (f : 3^j*(x+1) = 2^j*(2^s*w+1)) (g : 0 < r) : j ≤ i := by
    by_contra! lt
    have u := cut e (le_refl i)
    rw [Nat.sub_self,pow_zero,pow_zero,one_mul,one_mul] at u
    have v := cut f lt.le
    have z : 2 ∣ 2^r*w := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : r ≠ 0)) _
    have z' : 2 ∣ 3^(j-i)*(U^[i] x+1) := by
      rw [v]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j-i ≠ 0)) _
    have m := (((by decide : Nat.Coprime 2 3).pow_right (j-i))).dvd_of_dvd_mul_left z'
    omega
  have bd := le_antisymm (ub q p l) (ub p q h)
  subst d
  have e := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) (p.symm.trans q)
  exact (pow_right_strictMono₀ (show (1:ℕ)<2 by decide)).injective
    (Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel e))

/-- After the first even peak at a power of two, there are no more
odd visits above one. -/
theorem down (d j : ℕ) : U^[j] (2^d) % 2 = 0 ∨ U^[j] (2^d) ≤ 2 := by
  by_cases h : d ≤ j
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm d,Function.iterate_add_apply]
    have z : U^[d] (2^d) = 1 := by simpa using U_iter_two_pow_mul d 1
    rw [z]
    have := after_one i
    omega
  have e : U^[j] (2^d) = 2^(d-j) := by
    simpa only [← pow_add,show j+(d-j)=d by omega] using U_iter_two_pow_mul j (2^(d-j))
  rw [e]
  exact Or.inl (Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega)))

theorem apart (p : Pass (2^d) a x) (q : Pass (2^d) c y)
    (odd : y%2 = 1) (large : 2 < y) (e : U^[j] x = y) : a = c := by
  obtain ⟨ha,b,_,g,_⟩ := p
  obtain ⟨hc,r,_,f,_⟩ := q
  by_cases h : j ≤ b
  · have z := cut g h
    rw [e] at z
    exact different z f (by omega) (by omega) (by positivity)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ j by omega)
  have pk := cut g (le_refl b)
  rw [Nat.sub_self,pow_zero,pow_zero,one_mul,one_mul,← pow_add] at pk
  rw [Nat.add_comm b,Function.iterate_add_apply,Nat.add_right_cancel pk] at e
  have := down (a+d) i
  omega

theorem realize (ha : 3 ≤ a) (p : 0 < b) (s : 3^(b+1) ∣ 2^a*w+1)
    (le : level a b ≤ 5) (hi : 10/3 < level a b) (h : ∀ j < b, 5 < level a j)
    (hw : 24 ≤ w) :
    ∃ x, x%2 = 1 ∧ x%3 ≠ 0 ∧ 3*w ≤ 4*x ∧ 2*x < 3*w ∧ Pass w a x := by
  obtain ⟨x,_,eq,hit,cnt⟩ := Force.incoming p
    (dvd_trans (pow_dvd_pow 3 (Nat.le_succ b)) s)
  have even : 2 ∣ x+1 :=
    dvd_trans (dvd_pow_self _ (by omega : b ≠ 0)) (binary eq)
  have tri : 3 ∣ x+1 := by
    obtain ⟨t,ht⟩ := s
    rw [ht,pow_succ] at eq
    refine ⟨2^b*t,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^b) ?_⟩
    rw [eq]; ring
  have big : (8:ℝ) ≤ 2^a := by
    exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num) ha)
  have realEq : (3:ℝ)^b*(x+1) = 2^b*((2:ℝ)^a*w+1) := by exact_mod_cast eq
  have cross : ((x:ℝ)+1)*(4*2^a-1) = level a b * ((2:ℝ)^a*w+1) := by
    rw [level,div_pow]
    field_simp
    linear_combination (4*(2:ℝ)^a-1) * realEq
  have pos : 0 < (2:ℝ)^a*w+1 := by positivity
  have hw' : (24:ℝ) ≤ w := by exact_mod_cast hw
  have bound : (3:ℝ)*w ≤ 4*x ∧ (2:ℝ)*x < 3*w := by
    have lower := mul_lt_mul_of_pos_right hi pos
    have upper := mul_le_mul_of_nonneg_right le pos.le
    constructor
    · by_contra! bad
      linarith only [cross,lower,big,mul_lt_mul_of_pos_right bad (show (0:ℝ)<2^a by positivity),
        mul_le_mul_of_nonneg_left hw' (show (0:ℝ)≤2^a by positivity),Nat.cast_nonneg (α:=ℝ) x]
    · by_contra! bad
      linarith only [cross,upper,mul_le_mul_of_nonneg_right bad (show (0:ℝ)≤4*2^a-1 by linarith),
        mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α:=ℝ) w),big,hw']
  have band : 3*w ≤ 4*x ∧ 2*x < 3*w := by exact_mod_cast bound
  refine ⟨x,by omega,by omega,band.1,band.2,ha,b,p,eq,hit,?_,?_⟩
  · have z := transport eq cnt (Nat.zero_le b)
    simp only [Function.iterate_zero_apply,Nat.sub_zero] at z
    linarith
  intro j hj lj
  by_cases m : j ≤ b
  · rw [transport eq cnt m]
    linarith [h (b-j) (by omega)]
  let i := b+a-j
  have ip : 0 < i := by unfold i;omega
  have pk := cut eq (le_refl b)
  rw [Nat.sub_self,pow_zero,pow_zero,one_mul,one_mul] at pk
  have u : U^[j] x = 2^i*w := by
    rw [show j=(j-b)+b by omega, Function.iterate_add_apply,Nat.add_right_cancel pk]
    have z := U_iter_two_pow_mul (j-b) (2^i*w)
    rw [← mul_assoc,← pow_add,show j-b+i=a by unfold i;omega] at z
    exact z
  rw [u]
  change ((2^i*w : ℕ):ℝ)+6 < Charge.q (2^i*w) i * (w+4)
  rw [Charge.q,halves,pow_zero,div_one]
  push_cast
  have z : (2:ℝ) ≤ 2^i := by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) ip
  linarith

/-- The terminal power of two can be taken arbitrarily large. -/
theorem root (A M B : ℕ) : ∃ d ≥ B, 3^(M+1) ∣ 2^A*2^d+1 := by
  have v : 2^A%3 ≠ 0 := by
    have h := (show Nat.Coprime 3 2 by decide).pow_right A
    intro e
    have t := h.dvd_of_dvd_mul_left (show 3 ∣ 2^A*1 by simpa using Nat.dvd_of_mod_eq_zero e)
    omega
  obtain ⟨c,_,hc⟩ := Force.power_for v M
  have := Force.wait_large M B
  refine ⟨Force.waitSteps M B+c,by omega,?_⟩
  have z := (((Force.wait_residue M B).mul_right (2^c)).mul_right (2^A)).add_right 1
  rw [← pow_add,one_mul] at z
  rw [mul_comm]
  exact Nat.modEq_zero_iff_dvd.mp (z.trans (Nat.modEq_zero_iff_dvd.mpr hc))

/-- A single strict excursion causes unbounded row counts even in one
source band. The endpoint residual 3 comes from two further even steps. -/
theorem crowded (T k : ℕ) :
    ∃ d ≥ T, 2 ≤ d ∧ U^[d] (2^d) = 1 ∧
      Charge.q (2^d) 2 * ((U^[2] (2^d):ℝ)+1) = (2:ℝ)^d+4 ∧
      ∃ S : Finset ℕ, #S = k ∧ CombExternal.Fan S ∧
        ∀ x ∈ S, 3*2^d ≤ 4*x ∧ 2*x < 3*2^d ∧ ∃ a ≥ T, Pass (2^d) a x := by
  obtain ⟨A,M,f⟩ := stack T k
  obtain ⟨d,hd,ok⟩ := root A M (T+5)
  obtain ⟨S,cardS,cover⟩ := f (2^d) ok
  have high : 24 ≤ 2^d :=
    (show 24 ≤ 2^5 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have pick (a : ℕ) (m : a ∈ S) : ∃ x, x%2 = 1 ∧ x%3 ≠ 0 ∧
      3*2^d ≤ 4*x ∧ 2*x < 3*2^d ∧ Pass (2^d) a x := by
    obtain ⟨_,ha,_,b,p,s,l,r,z⟩ := cover a m
    exact realize ha p s l r z high
  choose! g hg using pick
  have one : Set.InjOn g S := by
    intro a m c l e
    exact apart (hg a m).2.2.2.2 (hg c l).2.2.2.2 (hg c l).1
      (by have := (hg c l).2.2.1; omega) (j:=0) e
  refine ⟨d,by omega,by omega,by simpa using U_iter_two_pow_mul d 1,?_,
    S.image g,(card_image_iff.mpr one).trans cardS,⟨?_,?_⟩,?_⟩
  · have h : (2:ℕ)^d = 2^2*2^(d-2) := by rw [← pow_add,show 2+(d-2)=d by omega]
    rw [h,U_iter_two_pow_mul,Charge.q,halves,pow_zero,div_one]
    have e : (2:ℝ)^d = 2^2*2^(d-2) := by rw [← pow_add,show 2+(d-2)=d by omega]
    rw [e]
    push_cast
    ring
  · intro x m
    obtain ⟨a,l,rfl⟩ := mem_image.mp m
    exact ⟨(hg a l).1,(hg a l).2.1⟩
  · intro x m y l j eq
    obtain ⟨a,u,rfl⟩ := mem_image.mp m
    obtain ⟨c,v,rfl⟩ := mem_image.mp l
    exact congrArg g (apart (hg a u).2.2.2.2 (hg c v).2.2.2.2
      (hg c v).1 (by have := (hg c v).2.2.1; omega) eq)
  intro x m
  obtain ⟨a,l,rfl⟩ := mem_image.mp m
  exact ⟨(hg a l).2.2.1,(hg a l).2.2.2.1,a,(cover a l).1,(hg a l).2.2.2.2⟩

end

#check level
#check stop
#check Pass
#check stack
#check binary
#check cut
#check transport
#check different
#check down
#check apart
#check realize
#check root
#check crowded

#print axioms level
#print axioms stop
#print axioms Pass
#print axioms stack
#print axioms binary
#print axioms cut
#print axioms transport
#print axioms different
#print axioms down
#print axioms apart
#print axioms realize
#print axioms root
#print axioms crowded

end OverpassExternal
