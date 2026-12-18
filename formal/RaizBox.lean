import RaizLayout
import RaizDelete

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


/-- Four vertices removable without loss. -/
def Box (E : α → Finset β) (G : Finset α) (e f : α) : Prop :=
  e ∈ G ∧ f ∈ G ∧ Disjoint (E e) (E f) ∧
  ∀ i ∈ G, i ≠ f → Hit E (E f) i → Hit E (E e) i

def Clean (E : α → Finset β) (G : Finset α) : Prop :=
  ∀ e f, ¬Box E G e f

omit [DecidableEq α] in
theorem Graph.close_box (h : Graph E G B D) (yD : y ∈ D) (zD : z ∈ D)
    (vD : v ∉ D) (uD : u ∉ D) (z' : z ∈ near E G y)
    (j : v ∈ near E G y) (k : u ∈ near E G v) (m : u ∈ near E G z)
    (clean : Clean E G) : False := by
  obtain ⟨e,g,s'⟩ := h.find z'
  obtain ⟨f,l,t⟩ := h.find k
  apply clean e f
  refine ⟨g,l,?_,?_⟩
  · rw [s',t]
    exact disjoint_left.mpr fun x a b =>
      have d := (insert_subset yD (singleton_subset_iff.mpr zD)) a
      (mem_insert.mp b).elim (fun n => vD (n ▸ d)) (fun n => uD (mem_singleton.mp n ▸ d))
  intro i j' d hit
  obtain ⟨x,b,c⟩ := hit
  have avail {x y u : β} (dx : x ∉ D) (dy : y ∈ D) (du : u ∉ D)
      (vy : y ∈ near E G x) (vu : u ∈ near E G x) (xe : x ∈ E i)
      (sf : E f = {x,u}) (ye : y ∈ E e) : Hit E (E e) i := by
    obtain ⟨w,o,r'⟩ := h.flip j' xe
    have q := two_only (h.degree _ (h.scope (near_symm vy)) dx)
      vy vu (fun r => du (r ▸ dy))
    rw [q] at o
    rcases mem_insert.mp o with rfl|a
    · exact ⟨_,by simp [r'],ye⟩
    exact (d (h.simple j' l (by rw [r',sf,mem_singleton.mp a]))).elim
  rw [t] at c
  rcases mem_insert.mp c with rfl|a
  · exact avail vD yD uD (near_symm j) k b t (by simp [s'])
  rw [mem_singleton.mp a] at b
  exact avail uD zD vD (near_symm m) (near_symm k) b (t.trans (pair_comm _ _))
    (by simp [s'])

omit [DecidableEq α] in
theorem Ticket.no_loop (b : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) (clean : Clean E G)
    (m : Ticket E G D I i) (n : Ticket E G D I j) (d : i.2 ∉ D) (t : j.2 ∈ D)
    (c : C ∈ blocks (marks E G I) (B \ I)) (ix : i.2 ∈ C) (jx : j.2 ∈ C)
    (g : j.1 ∈ near E G i.1) : False := by
  obtain ⟨miss,adj⟩ := m.light d
  obtain ⟨v,p⟩ := b.single h (m.free b h) d m.high adj
  obtain ⟨z,k,f⟩ := b.swap (m.free b h) d m.high miss adj p
  have block := twin (m.free b h) (b.toValid.ready h k) (fun w => d (w.symm ▸ k)) _ p f
  have eq := (mem_blocks.mp c).unique (mem_blocks.mp block) l.narrow ix (mem_insert_self _ _)
  rw [eq] at jx
  have wz : j.1 = z := (n.heavy t).2.symm.trans (mem_singleton.mp
    ((mem_insert.mp jx).resolve_left (fun w => d (w ▸ t))))
  have q := mem_marks.mp (show v ∈ marks E G I i.2 by rw [p]; simp)
  have w := mem_marks.mp (show v ∈ marks E G I z by rw [f]; simp)
  exact h.close_box m.high k d (mem_sdiff.mp (b.low q.2)).2
    (wz ▸ g) adj q.1 w.1 clean

end Sauer.Roots
