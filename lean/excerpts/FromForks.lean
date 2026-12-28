import FromTributaries

namespace ForksExternal
open Divergence Synthesis TributariesExternal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {a b x y z w : ℕ} {W : Finset ℕ}

/-- First common vertex in the order of the left orbit.
The starting point and both possible last edges must be accounted for. -/
theorem witness : Port {y} x w ↔
    w ∈ Grove {y} ∧ (x = w ∨ ∃ a ∈ Grove {x}, U a = w ∧ a ∉ Grove {y}) := by
  constructor
  · rintro ⟨h,i,r,pre⟩
    refine ⟨h,?_⟩
    cases i with
    | zero => exact Or.inl r
    | succ j =>
      exact Or.inr ⟨U^[j] x,⟨x,mem_singleton_self x,j,rfl⟩,
        by rw [Function.iterate_succ_apply'] at r; exact r,pre j (Nat.lt_succ_self _)⟩
  rintro ⟨h,rfl|⟨a,⟨u,hu,i,e⟩,r,absent⟩⟩
  · exact ⟨h,0,rfl,by simp⟩
  rw [mem_singleton] at hu
  subst u
  refine ⟨h,i+1,by rw [Function.iterate_succ_apply',e,r],?_⟩
  rintro j hj ⟨v,hv,l,g⟩
  apply absent
  refine ⟨v,hv,i-j+l,?_⟩
  rw [Function.iterate_add_apply,g,← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_of_lt_succ hj),e]

/-- Delete prefixes on both sides without assuming that the second
orbit first enters the first orbit at w. -/
theorem trim {r s i j : ℕ}
    (hi : U^[i] x = w) (fi : ∀ t < i, U^[t] x ∉ Grove {y})
    (hr : r ≤ i) (hj : U^[j] y = w) (hs : s ≤ j) :
    Port {U^[s] y} (U^[r] x) w := by
  refine ⟨⟨_,mem_singleton_self _,j-s,?_⟩,i-r,?_,?_⟩
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel hs,hj]
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel hr,hi]
  rintro t ht ⟨v,hv,l,g⟩
  rw [mem_singleton] at hv
  apply fi (t+r) (by omega)
  exact ⟨_,mem_singleton_self _,l+s,by rw [Function.iterate_add_apply,
    Function.iterate_add_apply,← hv,g]⟩

/-- A finite set containing every possible change of the label. -/
def zone (W : Finset ℕ) :=
  W ∪ W.image (fun t => 2*t) ∪ W.image (fun t => (2*t-1)/3)

theorem size (W : Finset ℕ) : #(zone W) ≤ 3 * #W := by
  unfold zone
  refine (card_union_le _ _).trans ?_
  have h := card_union_le W (W.image (fun t => 2*t))
  have a : #(W.image (fun t => 2*t)) ≤ #W := card_image_le
  have b : #(W.image (fun t => (2*t-1)/3)) ≤ #W := card_image_le
  omega

theorem cover (h : U a ∈ W) : a ∈ zone W := by
  by_cases even : a%2 = 0
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨U a,h,by rw [U_of_even even]; omega⟩))
  exact mem_union_right _ (mem_image.mpr
    ⟨U a,h,by rw [two_mul_U_of_odd (by omega : a%2=1)]; omega⟩)

/-- No oracle is supplied for evaluating this label. -/
def label (W : Finset ℕ) (x : ℕ) : Set ℕ × Set ℕ :=
  ({w | w ∈ W ∧ x = w}, {w | w ∈ zone W ∧ w ∈ Grove {x}})

theorem stable (h : x ∉ zone W) : label W x = label W (U x) := by
  have hx : x ∉ W := fun m => h (mem_union_left _ (mem_union_left _ m))
  have hu : U x ∉ W := fun m => h (cover m)
  apply Prod.ext
  · ext v
    change (v ∈ W ∧ x = v) ↔ (v ∈ W ∧ U x = v)
    constructor
    · rintro ⟨m,rfl⟩; contradiction
    · rintro ⟨m,e⟩; exact (hu (e.symm ▸ m)).elim
  ext v
  change (v ∈ zone W ∧ v ∈ Grove {x}) ↔ (v ∈ zone W ∧ v ∈ Grove {U x})
  simp only [Grove,Set.mem_ofPred_eq,mem_singleton,exists_eq_left]
  constructor
  · rintro ⟨m,i,rfl⟩
    cases i with
    | zero => exact (h m).elim
    | succ j => exact ⟨m,j,(Function.iterate_succ_apply U j x).symm⟩
  rintro ⟨m,j,rfl⟩
  exact ⟨m,j+1,Function.iterate_succ_apply U j x⟩

theorem decode (hw : w ∈ W) : Port {y} x w ↔
    w ∈ (label W y).2 ∧ (w ∈ (label W x).1 ∨
      ∃ a ∈ (label W x).2, U a = w ∧ a ∉ (label W y).2) := by
  rw [witness]
  have hz : w ∈ zone W := mem_union_left _ (mem_union_left _ hw)
  simp only [label,Set.mem_ofPred_eq,hz,hw,true_and]
  constructor
  · rintro ⟨p,q|⟨a,m,e,r⟩⟩
    · exact ⟨p,Or.inl q⟩
    exact ⟨p,Or.inr ⟨a,⟨cover (e.symm ▸ hw),m⟩,e,fun k => r k.2⟩⟩
  rintro ⟨p,q|⟨a,m,e,r⟩⟩
  · exact ⟨p,Or.inl q⟩
  exact ⟨p,Or.inr ⟨a,m.2,e,fun k => r ⟨m.1,k⟩⟩⟩

/-- For incomparable anchors, *every* ordered pair of predecessors
has exactly the same first common vertex, including on a cycle. -/
theorem rectangle (hx : x ∉ Grove {y}) (hy : y ∉ Grove {x})
    (m : Port {y} x w) (ha : x ∈ Grove {a}) (hb : y ∈ Grove {b}) :
    Port {b} a w := by
  rw [witness] at m ⊢
  simp only [Grove,Set.mem_ofPred_eq,mem_singleton,exists_eq_left] at hx hy m ha hb ⊢
  obtain ⟨⟨k,hk⟩,q⟩ := m
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain e|⟨v,⟨l,hl⟩,r,off⟩ := q
  · exact (hx ⟨k,hk.trans e.symm⟩).elim
  refine ⟨⟨k+j,by rw [Function.iterate_add_apply,hj,hk]⟩,
    Or.inr ⟨v,⟨l+i,by rw [Function.iterate_add_apply,hi,hl]⟩,r,?_⟩⟩
  rintro ⟨s,hs⟩
  rcases le_total j s with h|h
  · exact off ⟨s-j,by rw [← hj,← Function.iterate_add_apply,Nat.sub_add_cancel h,hs]⟩
  exact hy ⟨j-s+l,by rw [Function.iterate_add_apply,hl,← hs,
    ← Function.iterate_add_apply,Nat.sub_add_cancel h,hj]⟩

open Filter CanopyExternal

/-- A single column receives positive mass. The two thresholds for
the left and right samples may depend on the two anchors. -/
theorem heavy :
    ∃ c : ℝ, 0 < c ∧ ∀ x y w : ℕ, x%3 ≠ 0 → y%3 ≠ 0 →
      x ∉ Grove {y} → y ∉ Grove {x} → Port {y} x w →
      ∃ T : ℕ, ∀ N ≥ T, ∀ M ≥ T,
        c * N * M ≤ (x:ℝ) * y *
          ↑(((range N ×ˢ range M).filter (fun p => Port {p.2} p.1 w)).card) := by
  obtain ⟨c,hc,g⟩ := gain
  let A (r n : ℕ) := (range n).filter (fun a => r ∈ Grove {a})
  have one (r : ℕ) (h : r%3 ≠ 0) :
      ∀ᶠ n : ℕ in atTop, c*n ≤ (r:ℝ) * #(A r n) := by
    have u := g {r} r (fun a => r ∈ Grove {a})
      (by simp [h]) (by simp)
      (by rintro v hv a ⟨i,e⟩; rw [mem_singleton] at hv; subst v
          exact ⟨a,mem_singleton_self _,i,e⟩)
    simpa only [A,cnt,card_singleton,Nat.cast_one,mul_one] using u
  refine ⟨c*c,mul_pos hc hc,?_⟩
  intro x y w ux uy hx hy m
  obtain ⟨T,law⟩ := eventually_atTop.mp ((one x ux).and (one y uy))
  refine ⟨T,?_⟩
  intro N hn M hm
  have sub : A x N ×ˢ A y M ⊆
      (range N ×ˢ range M).filter (fun p => Port {p.2} p.1 w) := by
    intro p hp
    obtain ⟨r,s⟩ := mem_product.mp hp
    obtain ⟨a,ha⟩ := mem_filter.mp r
    obtain ⟨b,hb⟩ := mem_filter.mp s
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,rectangle hx hy m ha hb⟩
  calc
    _ = (c*N)*(c*M) := by ring
    _ ≤ ((x:ℝ) * #(A x N)) * ((y:ℝ) * #(A y M)) :=
      mul_le_mul (law N hn).1 (law M hm).2 (by positivity) (by positivity)
    _ = (x:ℝ)*y*↑(#(A x N ×ˢ A y M)) := by rw [card_product,Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) (by positivity)

end

#check witness
#check trim
#check zone
#check size
#check cover
#check label
#check stable
#check decode
#check rectangle
#check heavy

#print axioms witness
#print axioms trim
#print axioms zone
#print axioms size
#print axioms cover
#print axioms label
#print axioms stable
#print axioms decode
#print axioms rectangle
#print axioms heavy

end ForksExternal
