import FromBend
import Synthesis.LeaderSimple
import Synthesis.Postmark

namespace OvertakeExternal
open Finset Divergence Synthesis Review Synthesis.Route Synthesis.Charge
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {A K m i y r z t u : ℕ} {δ : ℝ}

/-- Numerical minimality against the full incoming tree. -/
def Smallest (m i : ℕ) : Prop :=
  ∀ y r, 0 < y → U^[r] y = U^[i] m → m ≤ y

/-- The two tests give different answers at some date, with no horizon. -/
def Split (m : ℕ) : Prop := ∃ i, ¬ (Smallest m i ↔ Optimal m i)

theorem floor (pos : 0 < m) (ok : Smallest m i ∨ Optimal m i) (h : t ≤ i) :
    m ≤ U^[t] m := by
  rcases ok with a|a
  · exact a _ (i-t) (raw_pos pos t) (by rw [← Function.iterate_add_apply,Nat.sub_add_cancel h])
  have b := ((a.prefix h).compare (r:=0) (raw_pos pos t) rfl).1
  rw [initial] at b
  have c := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) (U^[t] m))
  rw [one_mul,endpoint] at c
  exact Nat.cast_le (α:=ℝ) |>.mp ((le_add_of_nonneg_right (nonneg _ _)).trans c)

/-- The first point need not be above the floor. -/
theorem budget (size : m ≤ 2*A) (room : i ≤ A)
    (high : ∀ j, 0 < j → j ≤ i → A ≤ U^[j] m) : Charge.cost m i ≤ (i:ℝ) := by
  induction i with
  | zero => simp [Charge.cost]
  | succ i ih =>
    have h := ih (by omega) (fun j a b => high j a (by omega))
    have bound : q m i ≤ 3 := by
      by_cases e : i = 0
      · rw [e,initial]; norm_num
      have hl := mul_le_mul_of_nonneg_left
        (Nat.cast_le (α:=ℝ) |>.mpr (high i (by omega) (by omega))) (Charge.pos m i).le
      rw [endpoint] at hl
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<A by exact_mod_cast (by omega : 0<A))
      have hs : (m:ℝ) ≤ 2*A := by exact_mod_cast size
      linarith only [hl,h,hs,Nat.cast_le (α:=ℝ) |>.mpr (show i ≤ A by omega)]
    rcases Charge.step m i with ⟨_,he⟩|⟨_,he⟩ <;> push_cast <;> linarith only [he,h,bound]

/-- Use the power gap in either direction, including equal odd counts. -/
theorem spread (g : BendExternal.Gap K δ) (hi : i ≤ K) (hr : r ≤ K)
    (lt : q y r < q m i) : δ * q y r ≤ q m i - q y r := by
  have a := Charge.pos m i
  have b := Charge.pos y r
  have part {j k x w : ℕ} (hk : k ≤ K) (h : oddCount j x < oddCount k w) :
      δ * q w k ≤ |q x j - q w k| := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h.le
    have bad := g.2.2 d (by omega) (by have := oddCount_le k w; omega) j k
    have eq : q x j / q w k = (3:ℝ)^d * 2^j / 2^k := by
      rw [q,q,hd,pow_add]
      field_simp
    rw [← eq,div_sub_one (Charge.pos w k).ne',abs_div,abs_of_pos (Charge.pos w k)] at bad
    exact (le_div_iff₀ (Charge.pos _ _)).mp bad
  rcases lt_trichotomy (oddCount i m) (oddCount r y) with l|e|l
  · simpa only [abs_of_pos (sub_pos.mpr lt)] using part hr l
  · have h : 2^r < (2:ℝ)^i := by
      rw [q,q,e,div_lt_div_iff_of_pos_right (by positivity)] at lt
      exact lt
    have hl : r < i := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h
    have hh : 2*q y r ≤ q m i := by
      rw [q,q,e,← mul_div_assoc,← pow_succ']
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right g.2.1 b.le,b,hh]
  · have hh := part hi l
    rw [abs_of_neg (sub_neg.mpr lt)] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left lt.le g.1.le]

/-- A larger input cannot strictly beat a smaller one on two short paths
    when the latter has controlled correction. -/
theorem ordered (g : BendExternal.Gap K δ) (hi : i ≤ K) (hr : r ≤ K)
    (le : m ≤ y) (eq : U^[r] y = U^[i] m) (b : Charge.cost m i ≤ (K:ℝ))
    (room : (K:ℝ) < δ*y) : q m i ≤ q y r := by
  by_contra! h
  have a := mul_le_mul_of_nonneg_right (spread g hi hr h)
    (Nat.cast_nonneg (α:=ℝ) (U^[r] y))
  rw [mul_assoc,sub_mul,endpoint y r,eq,endpoint m i] at a
  linarith only [a,room,b,nonneg y r,mul_nonneg g.1.le (nonneg y r),
    Nat.cast_le (α:=ℝ) |>.mpr le]

/-- Once a short main path separates the orders, a long witness can be
    chosen below 4A, with a high suffix, in either direction. -/
theorem witness (g : BendExternal.Gap K δ) (ka : K ≤ A) (space : (K:ℝ) < δ*A)
    (p : 0 < m) (lo : A ≤ m) (hi : m ≤ 2*A) (time : i < K)
    (bad : ¬ (Smallest m i ↔ Optimal m i)) :
    ∃ y, 0 < y ∧ y ≤ 4*A ∧ ∃ r ≥ K, U^[r] y = U^[i] m ∧
      ∀ j, 0 < j → j ≤ r → A ≤ U^[j] y := by
  have room := space.trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr lo) g.1.le)
  by_cases sm : Smallest m i
  · have h : ¬ Optimal m i := fun o => bad (iff_of_true sm o)
    unfold Optimal at h
    push Not at h
    obtain ⟨y,r,win⟩ := h p
    obtain ⟨yp,eq,lt⟩ := prefer.mp win
    have large := sm y r yp eq
    have b := budget hi (time.le.trans ka)
      (fun j _ l => lo.trans (floor p (.inl sm) l))
    have b' : cost m i ≤ (K:ℝ) := b.trans (Nat.cast_le.mpr time.le)
    have ys : y ≤ m+K := by
      have c := win.limit
      have : (y:ℝ) ≤ m+K := by linarith only [c,b',nonneg y r]
      exact_mod_cast this
    refine ⟨y,yp,by omega,r,?_,eq,?_⟩
    · by_contra! short
      have rs := room.trans_le (mul_le_mul_of_nonneg_left
        (Nat.cast_le (α:=ℝ) |>.mpr large) g.1.le)
      exact (ordered g time.le short.le large eq b' rs).not_gt
        (lt.resolve_right (fun a => large.not_gt a.2))
    · intro j _ l
      exact lo.trans (sm _ (r-j) (raw_pos yp j)
        (by rw [← Function.iterate_add_apply,Nat.sub_add_cancel l,eq]))
  · have op : Optimal m i := by
      by_contra h
      exact bad (iff_of_false sm h)
    have ex : ∃ n y, 0 < y ∧ y < m ∧ U^[n] y = U^[i] m := by
      unfold Smallest at sm
      push Not at sm
      obtain ⟨y,r,a,b,c⟩ := sm
      exact ⟨r,y,a,c,b⟩
    let r := Nat.find ex
    obtain ⟨y,yp,ym,eq⟩ := Nat.find_spec ex
    have high (j) (a : 0 < j) (l : j ≤ r) : A ≤ U^[j] y := by
      apply lo.trans
      by_contra! low
      have lt : r-j < Nat.find ex := by change r-j < r; omega
      exact lt.not_ge (Nat.find_min' ex ⟨_,raw_pos yp j,low,
        by rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]; exact eq⟩)
    refine ⟨y,yp,by omega,r,?_,eq,high⟩
    by_contra! short
    have b := budget (show y ≤ 2*A by omega) (short.le.trans ka) high
    have cmp := op.compare yp eq
    have back := ordered g short.le time.le ym.le eq.symm
      (b.trans (Nat.cast_le.mpr short.le)) room
    exact ym.not_ge (cmp.2 (cmp.1.antisymm back))

/-- A low visit within K steps distinguishes dates modulo K on one high path. -/
theorem apart (drop : ∃ d ≤ K, U^[d] m < A) (keep : ∀ j ≤ i, A ≤ U^[j] m)
    (first : U^[t] z = U^[i] m) (later : ∀ j ≤ u, A ≤ U^[j] z)
    (res : t % K = u % K) : u ≤ t := by
  by_contra! lt
  obtain ⟨d,dk,low⟩ := drop
  have dv : K ∣ u-t := (Nat.modEq_iff_dvd' lt.le).mp (show t ≡ u [MOD K] from res)
  have l := Nat.le_of_dvd (by omega : 0 < u-t) dv
  have id : i < d := lt_of_not_ge (fun h => low.not_ge (keep d h))
  have a := later (d-i+t) (by omega)
  rw [Function.iterate_add_apply,first,← Function.iterate_add_apply,Nat.sub_add_cancel id.le] at a
  exact low.not_ge a

/-- Each mark has K+1 high slots and two sets of K low slots.
    The third index stores a residue, never the absolute meeting time. -/
def Slot (A K m : ℕ) (p : ℕ × ℕ) (b a : ℕ) : Prop :=
  (b = 0 ∧ p = Bits.marked K m ∧ a = m % (K+1) ∧ Charge.cost m K ≤ K) ∨
  ((∃ d ≤ K, U^[d] m < A) ∧ ∃ i t,
    (∀ j ≤ i, A ≤ U^[j] m) ∧ U^[t] p.1 = U^[i] m ∧
    (∀ j ≤ t, A ≤ U^[j] p.1) ∧ a = t % K ∧
    ((b = 1 ∧ Smallest m i) ∨ (b = 2 ∧ Optimal m i)))

theorem assign (g : BendExternal.Gap K δ) (kp : 0 < K) (ka : K ≤ A)
    (space : (K:ℝ) < δ*A) (lo : A ≤ m) (hi : m ≤ 2*A) (bad : Split m) :
    ∃ p ∈ (Icc 1 (4*A)).image (Bits.marked K), ∃ b < 3, ∃ a < K+1, Slot A K m p b a := by
  by_cases drop : ∃ d ≤ K, U^[d] m < A
  · obtain ⟨i,diff⟩ := bad
    have ok : Smallest m i ∨ Optimal m i := by tauto
    have stay (j) (l : j ≤ i) : A ≤ U^[j] m := lo.trans (floor (by omega) ok l)
    have early : i < K := by
      obtain ⟨d,dk,low⟩ := drop
      exact lt_of_not_ge (fun h => low.not_ge (stay _ (dk.trans h)))
    obtain ⟨y,yp,ys,r,kr,eq,high⟩ := witness g ka space (by omega) lo hi early diff
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le kr
    have stamp : Bits.marked K y ∈ (Icc 1 (4*A)).image (Bits.marked K) :=
      mem_image_of_mem _ (mem_Icc.mpr ⟨yp,ys⟩)
    have meet : U^[t] (Bits.marked K y).1 = U^[i] m := by
      change U^[t] (U^[K] y) = _
      rw [← Function.iterate_add_apply,Nat.add_comm t,← ht,eq]
    have safe (j) (l : j ≤ t) : A ≤ U^[j] (Bits.marked K y).1 := by
      change A ≤ U^[j] (U^[K] y)
      rw [← Function.iterate_add_apply]
      exact high _ (by omega) (by omega)
    have tiny : t%K < K+1 := (Nat.mod_lt t kp).trans (Nat.lt_succ_self _)
    rcases ok with h|h
    · exact ⟨_,stamp,1,by decide,_,tiny,.inr
        ⟨drop,i,t,stay,meet,safe,rfl,.inl ⟨rfl,h⟩⟩⟩
    · exact ⟨_,stamp,2,by decide,_,tiny,.inr
        ⟨drop,i,t,stay,meet,safe,rfl,.inr ⟨rfl,h⟩⟩⟩
  · push Not at drop
    exact ⟨_,mem_image_of_mem (Bits.marked K) (mem_Icc.mpr (by omega : 1 ≤ m ∧ m ≤ 4*A)),
      0,by decide,_,Nat.mod_lt m (Nat.succ_pos K),.inl
        ⟨rfl,rfl,rfl,budget hi ka (fun j _ hj => drop j hj)⟩⟩

theorem same {a b : ℕ} {p : ℕ × ℕ}
    (x : Slot A K m p b a) (y' : Slot A K y p b a) : m = y := by
  rcases x with ⟨b0,pm,am,cm⟩ | ⟨dm,i,t,mi,eq,hi,am,sm⟩ <;>
    rcases y' with ⟨b1,py,ay,cy⟩ | ⟨dy,r,u,yr,er,hr,ay,sy⟩
  · have both := pm.symm.trans py
    obtain ⟨e,f⟩ := Prod.mk.inj both
    have h : q m K = q y K := by rw [q,q,f]
    have z := endpoint m K
    rw [h,e,endpoint] at z
    have l : m ≤ y+K := by
      have : (m:ℝ) ≤ y+K := by linarith only [z,cy,nonneg m K]
      exact_mod_cast this
    have t : y ≤ m+K := by
      have : (y:ℝ) ≤ m+K := by linarith only [z,cm,nonneg y K]
      exact_mod_cast this
    have res : m ≡ y [MOD K+1] := am.symm.trans ay
    rcases lt_trichotomy m y with lt|e|gt
    · have h := Nat.le_of_dvd (by omega : 0 < y-m) ((Nat.modEq_iff_dvd' lt.le).mp res)
      omega
    · exact e
    · have h := Nat.le_of_dvd (by omega : 0 < m-y) ((Nat.modEq_iff_dvd' gt.le).mp res.symm)
      omega
  · rcases sy with h|h <;> omega
  · rcases sm with h|h <;> omega
  · have tu := (apart dy yr er hi (ay.symm.trans am)).antisymm
      (apart dm mi eq hr (am.symm.trans ay))
    subst u
    have e := eq.symm.trans er
    rcases sm with ⟨_,sm⟩|⟨_,sm⟩ <;> rcases sy with ⟨_,sy⟩|⟨_,sy⟩
    · have mp : 0 < m := by
        obtain ⟨d,_,hd⟩ := dm
        have := mi 0 (Nat.zero_le _)
        rw [Function.iterate_zero_apply] at this
        omega
      have yp : 0 < y := by
        obtain ⟨d,_,hd⟩ := dy
        have := yr 0 (Nat.zero_le _)
        rw [Function.iterate_zero_apply] at this
        omega
      exact (sm _ _ yp e.symm).antisymm (sy _ _ mp e)
    · omega
    · omega
    · exact (sm.unique sy e).1

/-- One exceptional set for all main and competing dates together. -/
theorem count (g : BendExternal.Gap K δ) (kp : 0 < K) (ka : K ≤ A)
    (space : (K:ℝ) < δ*A) :
    #((Ico A (2*A)).filter Split) ≤
      #((Icc 1 (4*A)).image (Bits.marked K)) * (3*(K+1)) := by
  let D := (Ico A (2*A)).filter Split
  let P := (Icc 1 (4*A)).image (Bits.marked K)
  let C := P ×ˢ (range 3 ×ˢ range (K+1))
  have f (m) (hm : m ∈ D) : ∃ c ∈ C, Slot A K m c.1 c.2.1 c.2.2 := by
    obtain ⟨u,v⟩ := mem_filter.mp hm
    obtain ⟨l,h⟩ := mem_Ico.mp u
    obtain ⟨p,hp,b,hb,a,ha,tag⟩ := assign g kp ka space l h.le v
    exact ⟨(p,b,a),mem_product.mpr
      ⟨hp,mem_product.mpr ⟨mem_range.mpr hb,mem_range.mpr ha⟩⟩,tag⟩
  choose! j hj sj using f
  have inj : Set.InjOn j (↑D : Set ℕ) := by
    intro m hm y hy e
    have s := sj m hm
    rw [e] at s
    exact same s (sj y hy)
  have h : #D ≤ #C := card_le_card_of_injOn j hj inj
  simpa only [C,card_product,card_range] using h

open Filter Topology in
/-- Uniform in both unbounded dates. Only the local audited image exponent
    is used here. The stronger paper input is applied separately. -/
theorem dyadic : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (#((Ico (2^n) (2*2^n)).filter Split) : ℝ) ≤ C * n * Bits.baseRate^n := by
  obtain ⟨C,hc,cap⟩ := Bits.all_clocks CollatzExternal.abc_input
  have br : 0 < Bits.baseRate := lt_trans zero_lt_one Bits.rate_gt
  refine ⟨C*Bits.baseRate^2*500000000,by positivity,?_⟩
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/153000000^3))
  have tends : Tendsto (fun n => Bits.shortTime (n+2)) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => n) (by intro n; unfold Bits.shortTime; omega) tendsto_id
  filter_upwards [lim,eventually_ge_atTop 1,tends.eventually (BendExternal.separate 1 one_pos)]
    with n small hn g
  let K := Bits.shortTime (n+2)
  have kp : 0 < K := by unfold K Bits.shortTime; omega
  have kl : K ≤ n*153000000 := by unfold K Bits.shortTime; omega
  have cube : K^3 < 2^n := by
    change (n:ℝ)^3/2^n < 1/153000000^3 at small
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow] at small
    refine (Nat.pow_le_pow_left kl 3).trans_lt ?_
    exact_mod_cast small
  have ka : K ≤ 2^n := (Nat.le_self_pow (by decide : 3 ≠ 0) K).trans cube.le
  have space : (K:ℝ) < (K:ℝ)^(-(1+(1:ℝ))) * ((2^n:ℕ):ℝ) := by
    rw [Real.rpow_neg (by positivity),show (1:ℝ)+1 = (2:ℕ) by norm_num,
      Real.rpow_natCast,inv_mul_eq_div,lt_div_iff₀ (by positivity),← pow_succ']
    exact_mod_cast cube
  have tally := count g kp ka space
  have eq : Icc 1 (4*2^n) = Ico 1 (1+2^(n+2)) := by
    ext x
    rw [mem_Icc,mem_Ico,pow_add]
    norm_num
    omega
  rw [eq] at tally
  have h := Nat.cast_le (α:=ℝ) |>.mpr tally
  rw [Nat.cast_mul] at h
  have slots : ((3*(K+1):ℕ):ℝ) ≤ 500000000*(n:ℝ) := by
    exact_mod_cast (show 3*(K+1) ≤ 500000000*n by omega)
  calc
    _ ≤ _ := h
    _ ≤ C*Bits.baseRate^(n+2)*(500000000*n) :=
      mul_le_mul (cap (n+2) 1 K le_rfl).1 slots (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring

#check Smallest
#check Split
#check floor
#check budget
#check spread
#check ordered
#check witness
#check apart
#check Slot
#check assign
#check same
#check count
#check dyadic

#print axioms Smallest
#print axioms Split
#print axioms floor
#print axioms budget
#print axioms spread
#print axioms ordered
#print axioms witness
#print axioms apart
#print axioms Slot
#print axioms assign
#print axioms same
#print axioms count
#print axioms dyadic

end
end OvertakeExternal
