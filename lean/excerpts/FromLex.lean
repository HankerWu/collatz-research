import FromDepth

/-! Complexity in the alphabet of exact odd-step valuations.
    A late first occurrence on the shortcut clock forces many first
    occurrences on the odd clock, even with arbitrarily long zero runs. -/
namespace LexExternal
open Synthesis Divergence Review Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

def code (m n i : ℕ) := fun t : Fin n => a (orbit m (i+t.val))

/-- Pull the first occurrence of a shortcut word back to the odd block
    containing its first bit. It may start strictly inside that block. -/
theorem pull {m w B k : ℕ} (ho : Odd m) (hw : 0 < w)
    (h : S m B < wordCount m w k) :
    ∃ i < k, B ≤ i ∧ ∀ j < i, code m w j ≠ code m w i := by
  classical
  let V := (range (S m B)).image (wordAt m w)
  have hv : V.card ≤ S m B := card_image_le.trans_eq (card_range _)
  have hex : ∃ t : ℕ, t < k ∧ wordAt m w t ∉ V := by
    by_contra! hn
    apply h.not_ge
    refine le_trans (card_le_card ?_) hv
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact hn t (mem_range.mp ht)
  let t := Nat.find hex
  obtain ⟨ht,htv⟩ := Nat.find_spec hex
  have hbt : S m B ≤ t := le_of_not_gt fun hlt =>
    htv (mem_image.mpr ⟨t,mem_range.mpr hlt,rfl⟩)
  have ha := raw_after ho (t+1)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero
    (show oddCount (t+1) m ≠ 0 by intro he; rw [he,S_zero] at ha; omega)
  rw [hi] at ha
  change t+1 ≤ S m (i+1) at ha
  have hit : S m i ≤ t := Nat.le_of_lt_succ (raw_before (k:=t+1) ho (by omega))
  have hc := MarginExternal.clock_strict ho
  have hb := hc.lt_iff_lt.mp (show S m B < S m (i+1) by omega)
  have hend : t+w ≤ S m (i+w) := by
    rw [show i+w = i+1+(w-1) by omega,S_add]
    have := S_lower (odd_orbit ho (i+1)) (w-1)
    omega
  have := S_lower ho i
  refine ⟨i,by omega,by omega,?_⟩
  intro j hj he
  have equal (r : ℕ) (hr : i ≤ r) (hr' : r < i+w) (_ : S m r < t+w) :
      a (orbit m (r-(i-j))) = a (orbit m r) := by
    have eq := congrFun he ⟨r-i,by omega⟩
    change a (orbit m (j+(r-i))) = a (orbit m (i+(r-i))) at eq
    rwa [show j+(r-i) = r-(i-j) by omega,show i+(r-i) = r by omega] at eq
  obtain ⟨v,hv',hcopy⟩ := DepthExternal.good_run ho
    (show 0 < i-j by omega) (by omega) hit hend equal
  apply Nat.find_min hex hv'
  exact ⟨by omega, fun e => htv ((wordAt_eq.mpr hcopy) ▸ e)⟩

/-- One new short word supplies a whole interval of new long words. -/
theorem pack {m w b i k : ℕ} (hb : b+w ≤ i) (hk : i < k)
    (hf : ∀ j < i, code m w j ≠ code m w i) :
    ((range b).image (code m (2*w))).card + w ≤
      ((range k).image (code m (2*w))).card := by
  let f := code m (2*w)
  have fresh (j : ℕ) (hj : j ∈ Ico (i-w) i) (r : ℕ) (hr : r < j) : f r ≠ f j := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    intro he
    apply hf (r+(i-j)) (by omega)
    funext z
    have hz := z.isLt
    have h := congrFun he ⟨i-j+z.val,by omega⟩
    change a (orbit m (r+(i-j+z.val))) = a (orbit m (j+(i-j+z.val))) at h
    change a (orbit m (r+(i-j)+z.val)) = a (orbit m (i+z.val))
    rwa [← add_assoc,show j+(i-j+z.val) = i+z.val by omega] at h
  have distinct : ((Ico (i-w) i).image f).card = w := by
    rw [card_image_of_injOn, Nat.card_Ico]
    · omega
    intro r hr s hs he
    exact le_antisymm (le_of_not_gt fun h => fresh r hr s h he.symm)
      (le_of_not_gt fun h => fresh s hs r h he)
  have apart : Disjoint ((range b).image f) ((Ico (i-w) i).image f) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hy
    have := mem_range.mp hr
    have := mem_Ico.mp hj
    exact fresh j hj r (by omega) he.symm
  have sub : (range b).image f ∪ (Ico (i-w) i).image f ⊆ (range k).image f := by
    rw [← image_union]
    apply image_mono
    intro j hj
    simp only [mem_union,mem_range,mem_Ico] at hj ⊢
    omega
  have h := card_le_card sub
  rwa [card_union_of_disjoint apart,distinct] at h

/-- Uniform superlinear factor complexity on the exact valuation alphabet.
    Simplicity concerns only the first K*w shortcut inputs. -/
theorem complexity (C : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ w : ℕ in atTop, ∀ {m : ℕ}, Odd m →
      m ≤ 2^(w/K) → SimpleInputs m (K*w) →
      C*w < ((range (K*w)).image (code m (2*w))).card := by
  induction C with
  | zero =>
    refine ⟨2,le_rfl,?_⟩
    filter_upwards [eventually_gt_atTop 0] with w hw
    intro m _ _ _
    rw [zero_mul,card_pos]
    exact (nonempty_range_iff.mpr (by omega : 2*w ≠ 0)).image _
  | succ c ih =>
    obtain ⟨k,hk,hold⟩ := ih
    let r := 2*(k+1)+1
    let K := k+quadraticSpan r+fineScale r
    have hk' : k ≤ K := by unfold K; omega
    have hq : quadraticSpan r ≤ K := by unfold K; omega
    have hf : fineScale r ≤ K := by unfold K; omega
    have hp : 0 < fineScale r := by unfold fineScale quadraticSpan; positivity
    refine ⟨K,hk.trans hk',?_⟩
    filter_upwards [hold,CollatzExternal.quadratic_finite r,eventually_gt_atTop 0] with w h₁ h₂ hw
    intro m ho hm hs
    have small {s : ℕ} (h : 0 < s) (hl : s ≤ K) : m ≤ 2^(w/s) :=
      hm.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left hl h))
    have short {s : ℕ} (h : s ≤ K) : SimpleInputs m (s*w) := fun i hi j hj =>
      hs i (hi.trans_le (Nat.mul_le_mul_right w h)) j (hj.trans_le (Nat.mul_le_mul_right w h))
    have hprev := h₁ ho (small (by omega) hk') (short hk')
    have hraw := h₂ m ho.pos (small hp hf) (short hq)
    have ht := odd_floor_prefix ho.pos (show m < 2^(w+1) from
      hm.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.div_le_self ..))))
      (S m (k*w+w))
    rw [odd_endpoint ho] at ht
    have hbound : S m (k*w+w) ≤ r*w := by
      unfold r
      rw [add_mul, mul_assoc, add_mul,one_mul]
      omega
    obtain ⟨i,hi,hb,hl⟩ := pull ho hw (hbound.trans_lt hraw)
    have hnew := pack hb (hi.trans_le (Nat.mul_le_mul_right w hq)) hl
    rw [Nat.succ_mul]
    omega

/-- A word missing the neighborhoods of all exceptional intervals is
    preserved along its entire rotation orbit. -/
theorem upper {m P h n D : ℕ} {F : Finset ℕ} (hp : 0 < P)
    (he : orbit m P = m) (hn : n ≤ P)
    (hf : ∀ i < P, a (orbit m i) ≠ a (orbit m (i+h)) → ∃ j ∈ F, j ≤ i ∧ i < j+D) :
    ((range P).image (code m n)).card ≤ Nat.gcd P h + F.card*(D+n) := by
  let W := (F ×ˢ range (D+n)).image fun p => code m n (p.1+P-n+p.2)
  have per := LagCountExternal.lap he
  have pc : Function.Periodic (code m n) P := by
    intro i
    funext t
    simp only [code, Nat.add_right_comm i P, per (i+_)]
  have eq {u v : ℕ} (hm : u ≡ v [MOD P]) : code m n u = code m n v :=
    (pc.map_mod_nat _).symm.trans ((congrArg (code m n) hm).trans (pc.map_mod_nat _))
  have shift {i : ℕ} (hi : code m n i ∉ W) : code m n (i+h) = code m n i := by
    funext t
    by_contra hh
    have hw : a (orbit m ((i+t.val)%P)) ≠ a (orbit m ((i+t.val)%P+h)) := by
      rw [orbit_add m ((i+t.val)%P), per.map_mod_nat, ← orbit_add, Nat.add_right_comm i t.val]
      exact Ne.symm hh
    obtain ⟨j,hj,hl,hr⟩ := hf _ (Nat.mod_lt _ hp) hw
    let u := (i+t.val)%P-j+(n-t.val)
    have hm : j+P-n+u ≡ i [MOD P] := by
      apply Nat.ModEq.add_right_cancel' t.val
      rw [show j+P-n+u+t.val = (i+t.val)%P+P by unfold u; omega]
      simp [Nat.ModEq]
    apply hi
    refine mem_image.mpr ⟨(j,u),mem_product.mpr ⟨hj,mem_range.mpr (by unfold u; omega)⟩,?_⟩
    change code m n (j+P-n+u) = code m n i
    exact eq hm
  have sub : (range P).image (code m n) ⊆ (range (Nat.gcd P h)).image (code m n) ∪ W := by
    intro w hw
    obtain ⟨i,hiP,rfl⟩ := mem_image.mp hw
    by_cases hi : code m n i ∈ W
    · exact mem_union.mpr (.inr hi)
    apply mem_union.mpr
    left
    refine mem_image.mpr ⟨i % Nat.gcd P h,mem_range.mpr (Nat.mod_lt _ (Nat.gcd_pos_of_pos_left _ hp)),?_⟩
    have reps (k : ℕ) : code m n (i+h*k) = code m n i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact (shift (by rwa [ih])).trans ih
    let g := Nat.gcd P h
    have ha : P-i+i%g ≡ 0 [MOD g] := by
      apply Nat.ModEq.add_right_cancel' i
      rw [Nat.add_right_comm, Nat.sub_add_cancel (mem_range.mp hiP).le]
      exact (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left P h)).add
        (show i%g ≡ i [MOD g] by simp [Nat.ModEq])
    obtain ⟨v,hv,hu⟩ := Nat.chineseRemainder' (n:=P) (m:=h) ha
    obtain ⟨k,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hu
    have ht := hv.add_left i
    rw [← Nat.add_assoc, Nat.add_sub_of_le (mem_range.mp hiP).le] at ht
    have hm : i+h*k ≡ i%g [MOD P] := ht.trans (by simp [Nat.ModEq])
    exact (eq hm).symm.trans (reps k)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (card_image_le.trans_eq (card_range _))
    (card_image_le.trans_eq (by rw [card_product,card_range]))

/-- A fixed number of short exceptional intervals forces bounded
    order of the rotation. The reference point need not be a minimum. -/
theorem rotation (A : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ P : ℕ in atTop, ∀ {m h D : ℕ} {F : Finset ℕ},
      Odd m → 1 < m → LeastReturn m P → F.card ≤ A →
      (∀ i < P, a (orbit m i) ≠ a (orbit m (i+h)) → ∃ j ∈ F, j ≤ i ∧ i < j+D) →
      P < K*(Nat.gcd P h+F.card*D) := by
  obtain ⟨K,hK,hn⟩ := complexity (2*A+1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hn
  refine ⟨K,hK,?_⟩
  filter_upwards [DepthExternal.seed_window 1 (by decide),
    eventually_ge_atTop (N*K),eventually_ge_atTop (2^(2*(2*K*K+1)))] with P hseed hP hbig
  intro m h D F ho hm hp ha hf
  obtain ⟨j,hj,_,hr⟩ := hp.minimum ho hm
  let v := orbit m j
  have hv : Odd v := odd_orbit ho j
  let w := P/K
  have sw : K*w ≤ P := Nat.mul_div_le P K
  have simple : SimpleInputs v (K*w) := by
    have hl := sw.trans (S_lower hv P)
    exact fun i hi k hk => hr.inputs hv i (hi.trans_le hl) k (hk.trans_le hl)
  have tiny : v ≤ 2^(w/K) := by
    have hs := hseed (h:=0) hj hr (by simp)
    have ht := odd_floor_prefix hv.pos Nat.lt_log2_self (S v P)
    rw [odd_endpoint hv] at ht
    have hu := (Nat.le_log2 hp.1.ne').mpr hbig
    have he : 2*K*K+1 ≤ 2^(P.log2/(2*1)) :=
      le_trans (by omega : 2*K*K+1 ≤ P.log2/(2*1)) (Nat.lt_two_pow_self.le)
    have ht' := (Nat.mul_le_mul_left (v.log2+1+S v 0) he).trans hs
    change (v.log2+1+S v 0)*(2*K*K+1) ≤ S v P at ht'
    rw [S_zero,add_zero,mul_add,mul_one,show (v.log2+1)*(2*K*K) =
      2*((v.log2+1)*K*K) by ring] at ht'
    have hK' : 0 < K := by omega
    refine Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) ?_)
    apply (Nat.le_div_iff_mul_le hK').mpr
    apply (Nat.le_div_iff_mul_le hK').mpr
    omega
  have low := hN w ((Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr hP) hv tiny simple
  have sub : (range (K*w)).image (code v (2*w)) ⊆ (range P).image (code m (2*w)) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(j+i)%P,mem_range.mpr (Nat.mod_lt _ hp.1),?_⟩
    funext t
    unfold code v
    rw [orbit_add m ((j+i)%P),(LagCountExternal.lap hp.2.1).map_mod_nat,
      ← orbit_add,add_assoc,orbit_add m j]
  have hmax := upper hp.1 hp.2.1 ((Nat.mul_le_mul_right w hK).trans sw) hf
  have both := low.trans_le ((card_le_card sub).trans hmax)
  rw [add_mul,one_mul,mul_comm 2 A,mul_assoc] at both
  rw [mul_add F.card] at both
  have hfw := Nat.mul_le_mul_right (2*w) ha
  have hw : P/K < Nat.gcd P h+F.card*D := by
    change w < _
    omega
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mp hw


#check code
#check pull
#check pack
#check complexity
#check upper
#check rotation
#print axioms code
#print axioms pull
#print axioms pack
#print axioms complexity
#print axioms upper
#print axioms rotation

end
end LexExternal
