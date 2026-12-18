import RaizLeaf

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}
variable {r : Finset β → Bool → β} {p : Finset β → Bool}
variable {K : Finset (Finset β)} {i j : β × β}
variable {a : β × β → Finset β} {s : β × β → Bool} {T : Finset (β × β)}

variable {f : β × β → β} {H J' Y' : Finset (β × β)} {R S : Finset β}

variable {c : β}
local notation "leftSide" => roots (marks E G I) (B \ I) r (opposite p)
local notation "rightSide" => roots (marks E G I) (B \ I) r p

omit [DecidableEq α] in
theorem Ray.saved (rr : Ray E G D Z I K i c) (sch : Scheme E G D Z K)
    (w : Layout E G B D I r a s) (b : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) (u : W ⊆ Z)
    (q : Plan (tickets E G D I) K a s T H p) (j : i ∈ T) (d : i ∉ H) :
    Protected E G ((leftSide \ W) \ peeled E G leftSide D) Z c := by
  obtain ⟨eq,F,k,x,n,m,y,v'⟩ := q.rescue _ j d
  have t := ticket (sch.active _ k) x
  have t' := ticket (sch.active _ k) y
  obtain ⟨size,inj⟩ := tickets_pair (sch.active _ k) (sch.groups.live _ k) n
  have dis := sch.inner _ k size
  have distinct : i.1 ≠ m.1 := by
    intro g
    have e := inj x y g
    exact v' (e ▸ eq)
  have link := (rr.pair _ k x).2 _ (mem_tickets.mp y).1 distinct
  have inside := b.unserved h l (opposite p) t.high (t.light rr.low).1
  refine freed h inside (disjoint_left.mp dis (mem_tickets.mp x).1) u
    (negative w t' v') link ?_
  intro z g v
  by_contra vD
  have same := tickets_only (sch.active _ k) (sch.groups.live _ k) n x rr.low g vD
  have root := ((w _ t).keep rr.low (opposite p)).mp (same ▸ v)
  exact flip_ne _ (root.trans eq.symm)

omit [DecidableEq α] in
theorem Plan.right (q : Plan (tickets E G D I) K a s T H p)
    (sch : Scheme E G D Z K) (w : Layout E G B D I r a s)
    (j : U ∈ K) : ∃ x ∈ U, Protected E G rightSide D x := by
  obtain ⟨i,u,v⟩ := q.pos _ j
  exact ⟨_,(mem_tickets.mp u).1,(w _ (ticket (sch.active _ j) u)).tag.safe _ v⟩

omit [DecidableEq α] in
theorem Ray.required (rr : Ray E G D Z I K i c) (sch : Scheme E G D Z K)
    (z' : Branches E G D Z) (k : C ⊆ D) (odd : OddCycle E G C)
    (j : U ∈ K) (m : U ⊆ C) (x : i ∈ tickets E G D I U) : c ∈ C := by
  have n := (rr.pair _ j x).1
  have len := (tickets_pair (sch.active _ j) (sch.groups.live _ j) n).1
  have ix := (mem_tickets.mp x).1
  have y : ¬ U ⊆ {i.1} := fun a' => by
    have := card_le_card a'
    rw [len,card_singleton] at this
    omega
  obtain ⟨t,l,v⟩ := not_subset.mp y
  have edge := (rr.pair _ j x).2 t l (fun e => v (mem_singleton.mpr e.symm))
  exact z'.through k odd (m ix) (disjoint_left.mp (sch.inner _ j len) ix)
    (by rw [edge]; simp)

end Sauer.Roots
