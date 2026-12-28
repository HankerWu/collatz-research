import FromOvertake
import FromTributaries
import FromHeadMass

namespace CascadeExternal
open Finset Divergence Synthesis Review Synthesis.Route Synthesis.Charge
open OvertakeExternal TributariesExternal Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 950000

variable {a b n k j x y i r : ℕ}

/-- Targets still served optimally by a source on which the two
    decisions differ at some date, not necessarily the current one. -/
def Served (z : ℕ) : Prop := ∃ a i, Split a ∧ Optimal a i ∧ U^[i] a = z

def seeds (n : ℕ) := (range (2^(n+1))).filter Split

theorem count_seeds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (#(seeds n):ℝ) ≤ C*n^2*Bits.baseRate^n := by
  obtain ⟨D,hd,h⟩ := OvertakeExternal.dyadic
  obtain ⟨N,hn⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  let C := D + (#(seeds N):ℝ)
  have cp : 0 < C := by unfold C; positivity
  have br := Bits.rate_gt
  have bp : 0 < Bits.baseRate := by linarith
  refine ⟨C,cp,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n ge
  induction n, ge using Nat.le_induction with
  | base =>
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (hn N le_rfl).2
    exact le_trans (show (#(seeds N):ℝ) ≤ C by unfold C; linarith)
      ((le_mul_of_one_le_right cp.le (one_le_pow₀ hN (n:=2))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ br.le)))
  | succ n ge ih =>
    let W := (Ico (2^(n+1)) (2*2^(n+1))).filter Split
    have sub : seeds (n+1) ⊆ seeds n ∪ W := by
      intro x hx
      obtain ⟨hx,hs⟩ := mem_filter.mp hx
      by_cases lt : x < 2^(n+1)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lt,hs⟩)
      have := mem_range.mp hx
      rw [pow_succ'] at this
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨le_of_not_gt lt,this⟩,hs⟩)
    have size : (#(seeds (n+1)):ℝ) ≤ #(seeds n) + (#W:ℝ) := by
      exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
    have leaf : (#W:ℝ) ≤ C*(↑(n+1):ℝ)*Bits.baseRate^(n+1) :=
      (hn _ (by omega : N ≤ n+1)).1.trans (by
        have : D ≤ C := le_add_of_nonneg_right (Nat.cast_nonneg _)
        gcongr)
    have tree : (#(seeds n):ℝ) ≤ C*n^2*Bits.baseRate^(n+1) :=
      ih.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ br.le (by omega : n ≤ n+1))
        (by positivity))
    apply size.trans
    apply (add_le_add tree leaf).trans
    push_cast
    have : 0 ≤ C*(n:ℝ)*Bits.baseRate^(n+1) := by positivity
    linarith only [this]

/-- The forward closure may include cycles. Only its target count is used. -/
theorem block : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ D : Finset ℕ,
    (∀ v ∈ D, Served v ∧ 2^n ≤ v ∧ v < 2^(n+1)) →
    ∑ v ∈ D, (v:ℝ)⁻¹ ≤ C*n^3*(Bits.baseRate/2)^n := by
  obtain ⟨C,hc,seed⟩ := count_seeds
  obtain ⟨E,he,cap⟩ := Bits.all_clocks CollatzExternal.abc_input
  refine ⟨51000000*C+E,by positivity,?_⟩
  filter_upwards [seed,eventually_ge_atTop 1] with n hn pn
  intro D hd
  have reach : ∀ v ∈ D, v ∈ Grove (seeds n) := by
    intro v hv
    obtain ⟨⟨a,i,hs,op,rfl⟩,_,hi⟩ := hd _ hv
    have le : a ≤ U^[i] a := OvertakeExternal.floor op.1 (.inr op) le_rfl
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr (le.trans_lt hi),hs⟩,i,rfl⟩
  have sub : D ⊆ Ico (2^n) (2^n+2^n) := by
    intro v hv
    exact mem_Ico.mpr ⟨(hd v hv).2.1,by simpa only [pow_succ,mul_two] using (hd v hv).2.2⟩
  let t := Bits.shortTime n
  have img : (#(D.image (U^[t])):ℝ) ≤ E*Bits.baseRate^n :=
    (Nat.cast_le.mpr (card_le_card (image_mono _ sub))).trans (cap n (2^n) t le_rfl).2.1
  have cnt : (#D:ℝ) ≤ (51000000*C+E)*n^3*Bits.baseRate^n := by
    have h : (#D:ℝ) ≤ (t:ℝ)*#(seeds n) + (#(D.image (U^[t])):ℝ) := by
      exact_mod_cast TributariesExternal.loss reach t
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) img).trans ?_)
    have bp : 0 < Bits.baseRate := zero_lt_one.trans Bits.rate_gt
    have h3 := one_le_pow₀ (show (1:ℝ) ≤ n by exact_mod_cast pn) (n:=3)
    have m := mul_le_mul_of_nonneg_right h3 (show 0 ≤ E*Bits.baseRate^n by positivity)
    unfold t Bits.shortTime
    push_cast
    linarith only [m]
  calc
    _ ≤ ∑ _v ∈ D, ((2:ℝ)^n)⁻¹ := by
        apply sum_le_sum
        intro v hv
        apply inv_anti₀ (by positivity : (0:ℝ) < 2^n)
        exact_mod_cast (hd v hv).2.1
    _ = (#D:ℝ)*((2:ℝ)^n)⁻¹ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
        rw [div_pow,← mul_div_assoc,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right cnt (by positivity)

theorem tail {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ D : Finset ℕ, (∀ v ∈ D, Served v ∧ M ≤ v) →
      ∑ v ∈ D, (v:ℝ)⁻¹ < ε := by
  obtain ⟨C,hc,h⟩ := block
  obtain ⟨N,hn⟩ := eventually_atTop.mp h
  have ub : ‖Bits.baseRate/2‖ < 1 := by
    have p : 0 < Bits.baseRate := zero_lt_one.trans Bits.rate_gt
    rw [Real.norm_of_nonneg (by positivity),div_lt_iff₀ (by norm_num : (0:ℝ)<2),one_mul]
    simpa [Bits.baseRate] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (by norm_num : (0.9499541:ℝ)<1)
  let f := fun n : ℕ => C*(n^3*(Bits.baseRate/2)^n)
  have sum : Summable f := (summable_pow_mul_geometric_of_norm_lt_one 3 ub).mul_left C
  obtain ⟨S,hs⟩ := summable_iff_vanishing.mp sum _ (Iio_mem_nhds he)
  let B := N+S.sup id+1
  refine ⟨2^B,?_⟩
  intro D hd
  have low (v : ℕ) (hv : v ∈ D) : B ≤ v.log2 := by
    have t := (hd v hv).2.trans_lt Nat.lt_log2_self
    by_contra! h
    exact t.not_ge (Nat.pow_le_pow_right (by decide) h)
  have dis : Disjoint (D.image Nat.log2) S := by
    rw [disjoint_left]
    intro i hi hh
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    have u := low v hv
    have t : v.log2 ≤ S.sup id := le_sup (f:=id) hh
    unfold B at u
    omega
  apply lt_of_le_of_lt _ (show ∑ i ∈ D.image Nat.log2, f i < ε from hs _ dis)
  rw [← sum_fiberwise_of_maps_to (s:=D) (t:=D.image Nat.log2) (g:=Nat.log2)
    (fun _ hx => mem_image_of_mem _ hx)]
  apply sum_le_sum
  intro i hi
  have ge : N ≤ i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (show N ≤ B by unfold B; omega).trans (low v hv)
  unfold f
  rw [← mul_assoc]
  refine hn i ge _ ?_
  intro v hv
  obtain ⟨mem,rfl⟩ := mem_filter.mp hv
  have pos := (show 0 < 2^B by positivity).trans_le (hd v mem).2
  exact ⟨(hd v mem).1,Nat.log2_self_le pos.ne',Nat.lt_log2_self⟩

/-- A single cutoff is queried against all positive targets and all dates. -/
def Crossed (n : ℕ) : Prop :=
  ∃ a i y r, 0 < a ∧ a ≤ n ∧ n < y ∧ Optimal y r ∧ U^[i] a = U^[r] y

def Due (a j : ℕ) : Prop := Split a ∧ Optimal a j ∧ ¬ Optimal a (j+1)

theorem first (h : Crossed n) :
    ∃ b j, Due b j ∧ b ≤ n ∧ (n:ℝ)+1 ≤ b + Charge.cost b (j+1) := by
  obtain ⟨x,i,y,r,hx,xn,ny,oy,eq⟩ := h
  let P := fun a : ℕ => 0 < a ∧ ∃ t, U^[t] a = U^[r] y
  have ex : ∃ a, P a := ⟨x,hx,i,eq⟩
  let a := Nat.find ex
  obtain ⟨pa,t,ha⟩ : P a := Nat.find_spec ex
  have an : a ≤ n := (Nat.find_min' ex ⟨hx,i,eq⟩).trans xn
  have small (s : ℕ) (st : s ≤ t) : Smallest a s := by
    intro p l hp e
    refine Nat.find_min' ex ⟨hp,t-s+l,?_⟩
    rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,Nat.sub_add_cancel st,ha]
  let Q := fun s : ℕ => ∃ u l, n < u ∧ Optimal u l ∧ U^[s] a = U^[l] u
  have qq : ∃ s, Q s := ⟨t,y,r,ny,oy,ha⟩
  obtain ⟨s,es⟩ : ∃ s, Nat.find qq = s+1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    intro e
    obtain ⟨u,l,nu,op,hu⟩ : Q 0 := e ▸ Nat.find_spec qq
    have le : u ≤ U^[l] u := OvertakeExternal.floor op.1 (.inr op) le_rfl
    rw [← hu,Function.iterate_zero_apply] at le
    omega
  have st : s+1 ≤ t := es ▸ Nat.find_min' qq ⟨y,r,ny,oy,ha⟩
  obtain ⟨u,l,nu,op,hu⟩ : Q (s+1) := es ▸ Nat.find_spec qq
  obtain ⟨b,j,hb,ob⟩ := optimum (raw_pos pa s)
  have bn : b ≤ n := le_of_not_gt fun h =>
    Nat.find_min qq (show s < Nat.find qq by omega) ⟨b,j,h,ob,hb.symm⟩
  have join : U^[j+1] b = U^[l] u := by
    rw [Function.iterate_succ_apply',hb,← hu,Function.iterate_succ_apply']
  have lost : ¬ Optimal b (j+1) := fun h => by
    have := (h.unique op join).1
    omega
  have wrong : Split b := by
    by_cases ab : b = a
    · subst b
      exact ⟨j+1,fun h => lost (h.mp fun p v hp e =>
        small _ st p v hp (e.trans (join.trans hu.symm)))⟩
    have le := small s (by omega) b j ob.1 hb
    exact ⟨j,fun h => (by have := h.mpr ob a s pa hb.symm; omega)⟩
  refine ⟨b,j,⟨wrong,ob,lost⟩,bn,?_⟩
  have cmp := mul_le_mul_of_nonneg_right (op.compare ob.1 join).1
    (Nat.cast_nonneg (α:=ℝ) (U^[l] u))
  rw [endpoint,← join,endpoint] at cmp
  have sn : (n:ℝ)+1 ≤ u := by exact_mod_cast nu
  exact sn.trans ((le_add_of_nonneg_right (Charge.nonneg u l)).trans cmp)

def last (a : ℕ) : ℕ := if h : ∃ i, Due a i then Nat.find h else 0

theorem fixed (h : Due a j) : last a = j := by
  have ex : ∃ i, Due a i := ⟨j,h⟩
  rw [last,dite_eq_left ex]
  have b := Nat.find_min' ex h
  by_contra e
  exact (Nat.find_spec ex).2.2 (h.2.1.prefix (by omega))

def fee (a : ℕ) := Charge.cost a (last a+1) / a

/-- Even distinct branches eventually absorbed into the same cycle
    cannot charge the same protected input. -/
theorem account : ∃ C : ℝ, ∀ A : Finset ℕ, (∀ a ∈ A, Due a (last a)) →
    ∑ a ∈ A, fee a ≤ C := by
  obtain ⟨M,hm⟩ := tail (ε:=1) one_pos
  have nn (a : ℕ) : 0 ≤ fee a := div_nonneg (Charge.nonneg _ _) (Nat.cast_nonneg _)
  refine ⟨1+∑ a ∈ range M, fee a,?_⟩
  intro A ha
  rw [← sum_filter_add_sum_filter_not A (fun a => M ≤ a)]
  apply add_le_add
  · let H := A.filter fun a => M ≤ a
    let I := H.sigma (fun a => range (last a+1))
    let f := fun p : Σ _ : ℕ, ℕ => U^[p.2] p.1
    have guard {a j} (hx : (⟨a,j⟩ : Σ _ : ℕ, ℕ) ∈ I) :
        Split a ∧ Optimal a j ∧ M ≤ a := by
      obtain ⟨u,v⟩ := mem_sigma.mp hx
      obtain ⟨z,w⟩ := mem_filter.mp u
      exact ⟨(ha a z).1,(ha a z).2.1.prefix (Nat.le_of_lt_succ (mem_range.mp v)),w⟩
    have inj : Set.InjOn f ↑I := by
      rintro ⟨a,j⟩ hx ⟨b,k⟩ hy e
      obtain ⟨rfl,rfl⟩ := (guard hx).2.1.unique (guard hy).2.1 e
      rfl
    have room : ∑ v ∈ I.image f, (v:ℝ)⁻¹ < 1 := by
      apply hm
      intro v hv
      obtain ⟨⟨a,j⟩,e,rfl⟩ := mem_image.mp hv
      obtain ⟨s,o,lo⟩ := guard e
      exact ⟨⟨a,j,s,o,rfl⟩,lo.trans (OvertakeExternal.floor o.1 (.inr o) le_rfl)⟩
    let bill := fun a : ℕ => ∑ j ∈ range (last a+1), (U^[j] a:ℝ)⁻¹
    have paid : ∑ a ∈ H, bill a ≤ 1 := by
      rw [sum_image inj] at room
      unfold I at room
      rw [sum_sigma] at room
      exact room.le
    refine (sum_le_sum ?_).trans paid
    intro a h
    have high : bill a ≤ 1 := (single_le_sum (f:=bill)
      (fun a _ => by unfold bill; positivity) h).trans paid
    have g := (ha a (mem_filter.mp h).1).2.1
    have q := Charge.pos a (last a)
    have cost : Charge.cost a (last a+1) ≤ Charge.cost a (last a) + Charge.q a (last a) := by
      rcases Charge.step a (last a) with e|e <;> linarith only [e.2,q]
    exact (div_le_div_of_nonneg_right cost (Nat.cast_nonneg _)).trans
      (HeadMassExternal.spend g.1 high)
  · apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => nn a)
    intro a h
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2)

/-- The whole interval of lost cutoffs, not just its bottom point,
    is charged to a single source. -/
theorem fiber (pa : 0 < a) (T : Finset ℕ)
    (h : ∀ t ∈ T, a ≤ t ∧ (t:ℝ)+1 ≤ a + Charge.cost a (last a+1)) :
    ∑ t ∈ T, (t:ℝ)⁻¹ ≤ fee a := by
  rcases T.eq_empty_or_nonempty with rfl|ht
  · rw [sum_empty]
    exact div_nonneg (Charge.nonneg _ _) (Nat.cast_nonneg _)
  let m := T.max' ht
  have mem : m ∈ T := T.max'_mem ht
  have ma := h m mem
  have sub : T ⊆ Ico a (m+1) := by
    intro t u
    exact mem_Ico.mpr ⟨(h t u).1,Nat.lt_succ_of_le (T.le_max' _ u)⟩
  have width : (#T:ℝ) ≤ Charge.cost a (last a+1) := by
    have z := card_le_card sub
    rw [Nat.card_Ico] at z
    have le : (#T:ℝ) + a ≤ (m:ℝ)+1 := by
      exact_mod_cast (by omega : #T + a ≤ m+1)
    linarith only [le,ma.2]
  calc
    _ ≤ ∑ _ ∈ T, (a:ℝ)⁻¹ :=
      sum_le_sum fun t ht => inv_anti₀ (by positivity) (by exact_mod_cast (h t ht).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,fee,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right width (by positivity)

theorem finite_total : ∃ C : ℝ, ∀ T : Finset ℕ, (∀ n ∈ T, Crossed n) →
    ∑ n ∈ T, (n:ℝ)⁻¹ ≤ C := by
  obtain ⟨C,hc⟩ := account
  refine ⟨C,?_⟩
  intro T ht
  have witness (n : ℕ) : ∃ a, n ∈ T →
      Due a (last a) ∧ a ≤ n ∧ (n:ℝ)+1 ≤ a + Charge.cost a (last a+1) := by
    by_cases u : n ∈ T
    · obtain ⟨a,j,g,v,w⟩ := first (ht n u)
      exact ⟨a,fun _ => by rw [fixed g]; exact ⟨g,v,w⟩⟩
    exact ⟨0,fun h => False.elim (u h)⟩
  choose f ok using witness
  have due (a : ℕ) (h : a ∈ T.image f) : Due a (last a) := by
    obtain ⟨n,v,rfl⟩ := mem_image.mp h
    exact (ok n v).1
  rw [← sum_fiberwise_of_maps_to (s:=T) (t:=T.image f) (g:=f)
    (fun _ hx => mem_image_of_mem _ hx)]
  refine (sum_le_sum ?_).trans (hc _ due)
  intro a h
  apply fiber (due a h).2.1.1
  intro t ht
  obtain ⟨u,e⟩ := mem_filter.mp ht
  rw [← e]
  exact (ok t u).2

theorem summable : Summable (fun n : ℕ => if Crossed n then (n:ℝ)⁻¹ else 0) := by
  obtain ⟨C,hc⟩ := finite_total
  apply summable_of_sum_le (c:=C)
  · intro i
    change 0 ≤ if Crossed i then (i:ℝ)⁻¹ else 0
    split <;> positivity
  intro T
  rw [← sum_filter]
  exact hc _ (fun _ h => (mem_filter.mp h).2)

/-- Exactly the failure of equality between the forward set of the
    initial interval and the set it serves optimally, even on cycles. -/
theorem cutoff (n : ℕ) : ¬ Crossed n ↔
    Grove (Icc 1 n) = {z | ∃ a ∈ Icc 1 n, ∃ i, Optimal a i ∧ U^[i] a = z} := by
  constructor
  · intro h
    ext z
    constructor
    · rintro ⟨a,ha,i,rfl⟩
      obtain ⟨pa,an⟩ := mem_Icc.mp ha
      obtain ⟨y,r,eq,op⟩ := optimum (raw_pos pa i)
      have le : y ≤ n := le_of_not_gt fun l => h ⟨a,i,y,r,pa,an,l,op,eq.symm⟩
      exact ⟨y,mem_Icc.mpr ⟨op.1,le⟩,r,op,eq⟩
    rintro ⟨a,ha,i,_,e⟩
    exact ⟨a,ha,i,e⟩
  rintro eq ⟨a,i,y,r,pa,an,ny,o,h⟩
  have mem : U^[r] y ∈ Grove (Icc 1 n) := ⟨a,mem_Icc.mpr ⟨pa,an⟩,i,h⟩
  rw [eq] at mem
  obtain ⟨b,hb,j,p,e⟩ := mem
  have := (p.unique o e).1
  exact ny.not_ge (this ▸ (mem_Icc.mp hb).2)

theorem barrier (a : ℕ) : ∃ n ≥ a, ¬ Crossed n := by
  by_contra! h
  have sub := (summable_nat_add_iff (f:=fun n : ℕ => if Crossed n then (n:ℝ)⁻¹ else 0) a).mpr
    CascadeExternal.summable
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff a).mp
  have eq : (fun n : ℕ => if Crossed (n+a) then ((n+a:ℕ):ℝ)⁻¹ else 0) =
      fun n : ℕ => ((n+a:ℕ):ℝ)⁻¹ := by
    funext n
    exact ite_eq_left (h _ (Nat.le_add_left a n))
  rw [← eq]
  exact sub

/-- The next source can be any integer up to the winning source. -/
def Raise (b a : ℕ) : Prop :=
  a < b ∧ ∃ i y r, 0 < a ∧ b ≤ y ∧ Optimal y r ∧ U^[i] a = U^[r] y

theorem terminate : WellFounded Raise := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,hf⟩
  have grows : StrictMono f := strictMono_nat_of_lt_succ fun i => (hf i).1
  obtain ⟨n,le,good⟩ := barrier (f 0)
  have ex : ∃ i, n < f i := ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self _) (grows.id_le _)⟩
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro e
    have := Nat.find_spec ex
    rw [e] at this
    omega)
  have before := Nat.find_min ex (show i < Nat.find ex by omega)
  have after := Nat.find_spec ex
  rw [hi] at after
  obtain ⟨_,j,y,r,p,u,o,e⟩ := hf i
  exact good ⟨_,j,y,r,p,le_of_not_gt before,after.trans_le u,o,e⟩

/-- A numerical minimum that loses while still the minimum. -/
def Broken (a : ℕ) := 0 < a ∧ ∃ i, Smallest a i ∧ ¬ Optimal a i

/-- Strict increases end without skipping any intervening cutoff. -/
theorem maximal (h : Broken a) :
    ∃ b ≥ a, Broken b ∧ (∀ n, a ≤ n → n < b → Crossed n) ∧
      ∀ c, Raise c b → ¬ Broken c := by
  induction a using terminate.induction with
  | h a ih =>
    by_cases more : ∃ b, Raise b a ∧ Broken b
    · obtain ⟨b,g,hb⟩ := more
      obtain ⟨c,le,hc,cov,last⟩ := ih b g hb
      obtain ⟨ab,i,y,r,pa,by',op,e⟩ := g
      refine ⟨c,by omega,hc,?_,last⟩
      intro n an nc
      by_cases bn : b ≤ n
      · exact cov _ bn nc
      exact ⟨a,i,y,r,pa,an,by omega,op,e⟩
    exact ⟨a,le_rfl,h,fun _ h l => False.elim (l.not_ge h),
      fun b g hb => more ⟨b,g,hb⟩⟩

/-- For a terminal conflict, follow the winner only to its first
    smaller visitor. The terminal root itself must reach that point. -/
theorem rivals (no : ∀ b, Raise b a → ¬ Broken b)
    (low : Smallest a i) (op : Optimal y r) (meet : U^[i] a = U^[r] y)
    (pa : 0 < a) (ay : a < y) :
    ∃ s ≤ r, (∀ j < s, Smallest y j) ∧ ∃ t, U^[t] a = U^[s] y := by
  have ex : ∃ s, ¬ Smallest y s := ⟨r,fun h => ay.not_ge (h a i pa meet)⟩
  let s := Nat.find ex
  have sr : s ≤ r := Nat.find_min' ex (fun h => ay.not_ge (h a i pa meet))
  refine ⟨s,sr,fun j hj => not_not.mp (Nat.find_min ex hj),?_⟩
  have lost : ¬ Smallest y s := Nat.find_spec ex
  unfold Smallest at lost
  push Not at lost
  obtain ⟨v,l,hv,hit,vy⟩ := lost
  let P := fun b : ℕ => 0 < b ∧ ∃ k, U^[k] b = U^[s] y
  have ne : ∃ b, P b := ⟨v,hv,l,hit⟩
  let b := Nat.find ne
  obtain ⟨pb,k,e⟩ : P b := Nat.find_spec ne
  have by' : b < y := (Nat.find_min' ne ⟨hv,l,hit⟩).trans_lt vy
  have ab : a ≤ b := by
    apply low b (r-s+k) pb
    rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,Nat.sub_add_cancel sr,meet]
  rcases ab.eq_or_lt with eq|lt
  · exact ⟨k,by rw [eq,e]⟩
  have broken : Broken b := by
    refine ⟨pb,k,?_,?_⟩
    · intro p u hp h
      exact Nat.find_min' ne ⟨hp,u,h.trans e⟩
    intro ok
    exact by'.ne (ok.unique (op.prefix sr) e).1
  exact False.elim (no b ⟨lt,i,y,r,pa,by'.le,op,meet⟩ broken)

/-- Self-return, ordinary branch conflict (including a zero-step
    winner), or a meeting that comes back around a cycle. -/
theorem reduce (h : Broken a) :
    ∃ b ≥ a, (∀ n, a ≤ n → n < b → Crossed n) ∧
    ∃ i y r, 0 < i ∧ Smallest b i ∧ ¬ Optimal b i ∧
      (∀ j < i, Optimal b j) ∧ Optimal y r ∧ U^[i] b = U^[r] y ∧
      ((b = y ∧ r < i) ∨
       (b < y ∧ ∃ s ≤ r, (∀ j < s, Smallest y j) ∧
         (s = r ∨ s < r ∧ ∃ t > i, U^[t] b = U^[s] y))) := by
  obtain ⟨b,ab,⟨pb,w,sm,bad⟩,cross,no⟩ := maximal h
  have ex : ∃ i, ¬ Optimal b i := ⟨w,bad⟩
  let i := Nat.find ex
  have iw : i ≤ w := Nat.find_min' ex bad
  have lost : ¬ Optimal b i := Nat.find_spec ex
  have prev (j) (hj : j < i) : Optimal b j := not_not.mp (Nat.find_min ex hj)
  have low : Smallest b i := by
    intro p k hp e
    apply sm p (w-i+k) hp
    rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,Nat.sub_add_cancel iw]
  have ip : 0 < i := by
    by_contra! z
    have i0 : i = 0 := by omega
    rw [i0] at low lost
    apply lost
    refine ⟨pb,?_⟩
    intro u j win
    exact (zero_bound win).not_ge (low u j win.1 (prefer.mp win).2.1)
  obtain ⟨y,r,e,op⟩ := optimum (raw_pos pb i)
  refine ⟨b,ab,cross,i,y,r,ip,low,lost,prev,op,e.symm,?_⟩
  rcases (low y r op.1 e).eq_or_lt with hby|hby
  · subst y
    exact .inl ⟨rfl,lt_of_not_ge fun le => lost (op.prefix le)⟩
  obtain ⟨s,sr,before,t,join⟩ := rivals no low op e.symm pb hby
  refine .inr ⟨hby,s,sr,before,?_⟩
  rcases sr.eq_or_lt with same|earlier
  · exact .inl same
  have ge : i ≤ t := le_of_not_gt fun lt =>
    hby.ne ((prev t lt).unique (op.prefix sr) join).1
  exact .inr ⟨earlier,t,lt_of_le_of_ne ge (fun eq =>
    op.fresh earlier (join.symm.trans (by rw [← eq,e]))),join⟩

#check Served
#check seeds
#check count_seeds
#check block
#check tail
#check Crossed
#check Due
#check first
#check last
#check fixed
#check fee
#check account
#check fiber
#check finite_total
#check summable
#check cutoff
#check barrier
#check Raise
#check terminate
#check Broken
#check maximal
#check rivals
#check reduce

#print axioms Served
#print axioms seeds
#print axioms count_seeds
#print axioms block
#print axioms tail
#print axioms Crossed
#print axioms Due
#print axioms first
#print axioms last
#print axioms fixed
#print axioms fee
#print axioms account
#print axioms fiber
#print axioms finite_total
#print axioms summable
#print axioms cutoff
#print axioms barrier
#print axioms Raise
#print axioms terminate
#print axioms Broken
#print axioms maximal
#print axioms rivals
#print axioms reduce

end
end CascadeExternal
