import RawMap
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Delayed directed visits and the deficit in a finite score
-/

namespace Synthesis
open Divergence Finset

def SimpleRaw (m : ℕ) := Function.Injective (fun k : ℕ => U^[k] m)

end Synthesis

namespace Synthesis
open Divergence
open scoped Classical

/-- Distinctness of the inputs of k shortcut steps. State k is not tested. -/
def SimpleInputs (m k : ℕ) : Prop :=
  ∀ i, i < k → ∀ j, j < k → U^[i] m = U^[j] m → i = j

end Synthesis

namespace Synthesis.Route
open Divergence
variable {x y z j r : ℕ}

def Linked (x y : ℕ) : Prop := ∃ i j : ℕ, U^[i] x=U^[j] y

theorem Linked.symm (h : Linked x y) : Linked y x := by
  obtain ⟨i,j,he⟩ := h
  exact ⟨j,i,he.symm⟩

theorem Linked.trans (h : Linked x y) (g : Linked y z) : Linked x z := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨r,t,g⟩ := g
  refine ⟨r+i,j+t,?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply,h,← g,
    ← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm r]

theorem Linked.simple (h : Linked x y) (hs : SimpleRaw x) : SimpleRaw y := by
  obtain ⟨j,r,he⟩ := h.symm
  intro i k hv
  change U^[i] y=U^[k] y at hv
  have ht : U^[i+r] x=U^[k+r] x := by
    rw [Function.iterate_add_apply,Function.iterate_add_apply,← he,
      ← Function.iterate_add_apply,← Function.iterate_add_apply,
      Nat.add_comm i,Nat.add_comm k,Function.iterate_add_apply,Function.iterate_add_apply,hv]
  exact Nat.add_right_cancel (hs ht)

end Synthesis.Route

namespace RivalsExternal
open Synthesis Synthesis.Route Divergence Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

/-- A shared vertex witnessed within a finite observation horizon. -/
def Seen (t x y : ℕ) : Prop := ∃ i ≤ t, ∃ j ≤ t, U^[i] x = U^[j] y

def value (a b : ℕ) : ℕ := if Linked a b then (if SimpleRaw a then 1 else 2) else 0

def score (t a b : ℕ) : ℕ := if Seen t a b then (if SimpleInputs a (t+1) then 1 else 2) else 0

theorem reverse_seen {t x y : ℕ} (h : Seen t x y) : Seen t y x := by
  obtain ⟨i,hi,j,hj,e⟩ := h
  exact ⟨j,hj,i,hi,e.symm⟩

theorem forget {t x y : ℕ} (h : Seen t x y) : Linked x y := by
  obtain ⟨i,_,j,_,e⟩ := h
  exact ⟨i,j,e⟩

theorem extend_seen {s t x y z : ℕ} (h : Seen s x y) (g : Seen t y z) : Seen (s+t) x z := by
  obtain ⟨i,hi,j,hj,e⟩ := h
  obtain ⟨k,hk,l,hl,d⟩ := g
  refine ⟨k+i,by omega,j+l,by omega,?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply,e,← d,
    ← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm k]

theorem lower (t a b : ℕ) : score t a b ≤ value a b := by
  unfold score value
  split
  next h =>
    rw [ite_eq_left (forget h)]
    by_cases sim : SimpleRaw a
    · have si : SimpleInputs a (t+1) := fun _ _ _ _ h => sim h
      rw [ite_eq_left sim,ite_eq_left si]
    rw [ite_eq_right sim]
    split <;> decide
  exact Nat.zero_le _

/-- A first visit cannot follow a repetition anywhere on its preceding path. -/
theorem fresh {x y n : ℕ} (eq : U^[n] x = y) (first : ∀ m < n, U^[m] x ≠ y)
    {i j : ℕ} (lt : i < j) (le : j ≤ n) : U^[i] x ≠ U^[j] x := by
  intro rep
  apply first (n-j+i) (by omega)
  rw [Function.iterate_add_apply,rep,← Function.iterate_add_apply,Nat.sub_add_cancel le,eq]

/-- Any pair of certified representatives has a missing unit of score
    whenever the original directed pair is a delayed positive answer. -/
theorem missing {a b x y t : ℕ} (ax : Seen t a x) (by' : Seen t b y)
    (hit : ∃ n : ℕ, U^[n] x = y) (late : ∀ j ≤ 3*t, U^[j] x ≠ y) :
    score t a b < value a b := by
  let n := Nat.find hit
  have e : U^[n] x = y := Nat.find_spec hit
  have gt : 3*t < n := lt_of_not_ge fun h => late _ h e
  have link : Linked a b := (forget ax).trans ((show Linked x y from ⟨n,0,e⟩).trans (forget by').symm)
  rw [value,ite_eq_left link,score]
  split
  next meet =>
    have path := extend_seen (extend_seen (reverse_seen ax) meet) by'
    have ns : ¬ SimpleRaw a := by
      intro sa
      obtain ⟨i,hi,j,hj,h⟩ := path
      have bad : i = j+n := (forget ax).simple sa (by
        change U^[i] x = U^[j+n] x
        rw [Function.iterate_add_apply U j n x,e,h])
      omega
    have clean : SimpleInputs a (t+1) := by
      obtain ⟨k,hk,l,hl,p⟩ := ax
      have uniq (i j : ℕ) (ij : i < j) (hj : j ≤ t) (r : U^[i] a = U^[j] a) : False := by
        apply fresh e (fun m hm => Nat.find_min hit hm)
          (show i+l < j+l by omega) (by omega)
        rw [Function.iterate_add_apply,Function.iterate_add_apply,← p,
          ← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm i k,
          Nat.add_comm j k,Function.iterate_add_apply,Function.iterate_add_apply,r]
      intro i hi j hj eq
      exact le_antisymm (le_of_not_gt (fun h => uniq j i h (by omega) eq.symm))
        (le_of_not_gt (fun h => uniq i j h (by omega) eq))
    rw [ite_eq_left clean,ite_eq_right ns]
    decide
  split <;> decide

/-- An arbitrary certified list of still missing directed pairs.
    The same representatives may be used across pairs, never across sources. -/
theorem missed {S A : Finset ℕ} {t m : ℕ}
    (f : (↥S × Fin m) → ℕ) (hf : Function.Injective f)
    (ok : ∀ p, f p ∈ A ∧ Seen t (f p) p.1.val)
    (B : Finset (↥S × ↥S))
    (bad : ∀ p ∈ B, (∃ n : ℕ, U^[n] p.1.val = p.2.val) ∧
      ∀ j ≤ 3*t, U^[j] p.1.val ≠ p.2.val) :
    #B*m^2 + ∑ p ∈ A ×ˢ A, score t p.1 p.2 ≤ ∑ p ∈ A ×ˢ A, value p.1 p.2 := by
  let D := (A ×ˢ A).filter fun p => score t p.1 p.2 < value p.1 p.2
  let g : ((↥S × ↥S) × (Fin m × Fin m)) → ℕ × ℕ :=
    fun p => (f (p.1.1,p.2.1), f (p.1.2,p.2.2))
  have inj : Function.Injective g := by
    rintro ⟨⟨x,y⟩,i,j⟩ ⟨⟨z,w⟩,k,l⟩ eq
    have a := hf (Prod.mk.inj eq).1
    have b := hf (Prod.mk.inj eq).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
    rfl
  have sub : ((B ×ˢ (univ : Finset (Fin m × Fin m))).image g) ⊆ D := by
    intro p hp
    obtain ⟨⟨⟨x,y⟩,i,j⟩,h,rfl⟩ := mem_image.mp hp
    have hb := bad (x,y) (mem_product.mp h).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(ok (x,i)).1,(ok (y,j)).1⟩,
      missing (ok (x,i)).2 (ok (y,j)).2 hb.1 hb.2⟩
  have count : #B*m^2 ≤ #D := by
    simpa only [card_image_of_injective _ inj,card_product,card_univ,
      Fintype.card_prod,Fintype.card_fin,pow_two] using card_le_card sub
  have eq : #D = ∑ p ∈ A ×ˢ A,
      if score t p.1 p.2 < value p.1 p.2 then (1:ℕ) else 0 := by
    simp only [sum_boole, Nat.cast_id, D]
  refine (Nat.add_le_add_right count _).trans ?_
  rw [eq, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have := lower t p.1 p.2
  split <;> omega

end

#check Seen
#check value
#check score
#check reverse_seen
#check forget
#check extend_seen
#check lower
#check fresh
#check missing
#check missed

#print axioms Seen
#print axioms value
#print axioms score
#print axioms reverse_seen
#print axioms forget
#print axioms extend_seen
#print axioms lower
#print axioms fresh
#print axioms missing
#print axioms missed

end RivalsExternal
