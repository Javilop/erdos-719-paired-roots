import RaizWitness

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


noncomputable def peeled (E : α → Finset β) (G : Finset α) (R D : Finset β) : Finset β := by
  classical
  exact D.filter (Protected E G R D)

omit [DecidableEq α] in
theorem mem_peeled :
    x ∈ peeled E G R D ↔ x ∈ D ∧ Protected E G R D x := by
  classical
  exact mem_filter

omit [DecidableEq α] in
theorem freed (h : Graph E G B D) (u : x ∈ R) (v' : x ∉ Z)
    (w : W ⊆ Z) (j : y ∈ peeled E G R D)
    (k : near E G x ∩ D = {y,z})
    (l : ∀ t ∈ near E G x, t ∈ R → t ∈ D) :
    Protected E G ((R \ W) \ peeled E G R D) Z z := by
  intro i
  have xU : x ∈ (R \ W) \ peeled E G R D := by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨u,fun b => v' (w b)⟩,?_⟩
    intro g
    obtain ⟨t,d,⟨e,m,q⟩,_⟩ := (mem_peeled.mp g).2 u
    have r : x ∈ E e := by simp [q]
    have s' : t ∈ E e := by simp [q]
    have n : t ≠ x := fun v => d (v.symm ▸ (mem_peeled.mp g).1)
    exact d (l _ (mem_near.mpr ⟨n,e,(mem_filter.mp m).1,r,s'⟩)
      ((mem_filter.mp m).2 s'))
  have zg : z ∈ near E G x := (mem_inter.mp (show z ∈ near E G x ∩ D by simp [k])).1
  obtain ⟨e,m,g⟩ := h.find (near_symm zg)
  refine ⟨x,v',⟨e,mem_filter.mpr ⟨m,?_⟩,g⟩,?_⟩
  · rw [g]
    exact insert_subset i (singleton_subset_iff.mpr xU)
  intro r t a'
  obtain ⟨rG,b⟩ := mem_filter.mp t
  obtain ⟨v,q,s'⟩ := h.flip rG a'
  have rV : v ∈ E r := by simp [s']
  have f := b rV
  have ij : v ∈ near E G x ∩ D :=
    mem_inter.mpr ⟨q,l _ q (mem_sdiff.mp (mem_sdiff.mp f).1).1⟩
  rw [k] at ij
  rw [← mem_singleton.mp ((mem_insert.mp ij).resolve_left (fun d =>
    (mem_sdiff.mp f).2 (d.symm ▸ j)))]
  exact rV

omit [DecidableEq α] in
theorem negative (w : Layout E G B D I r a s)
    (t : Ticket E G D I i) (d : p (a i) ≠ s i) :
    i.1 ∈ peeled E G (roots (marks E G I) (B \ I) r (opposite p)) D :=
  mem_peeled.mpr ⟨t.high,(w _ t).tag.safe _ (oppose _ _ d)⟩

end Sauer.Roots
