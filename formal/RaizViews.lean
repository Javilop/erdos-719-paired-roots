import RaizLeft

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


structure View (E : α → Finset β) (G : Finset α) (B D Z W : Finset β)
    (K : Finset (Finset β)) (I R S : Finset β) : Prop where
  best : Best E G B D I
  side : S ⊆ B \ I
  route : Routed E G (B \ I) R S
  back : Routed E G (B \ I) S R
  left : Strong E (zone E G (R \ W)) 0
  right : ∀ F ∈ K, ∃ x ∈ F, Protected E G S D x
  rigid : ∀ x ∈ Z, x ∉ flex E G D → x ∈ R

theorem Scheme.views [Nonempty α] [Nonempty β] (sch : Scheme E G D Z K)
    (sub : rows E G D Z ⊆ K) (h : Graph E G B D) (z' : Branches E G D Z)
    (cl : Clean E G) :
    ∃ J ⊆ Z, ∀ W ⊆ Z, Sparse E G (Z \ W) → (J ⊆ W ∨ Z ⊆ W ∪ J) →
      ∃ I R S, View E G B D Z W K I R S := by
  obtain ⟨I,b⟩ := best_marks E G B D
  obtain ⟨r,l⟩ := select_roots (b.toValid.narrow h)
  obtain ⟨a,s,w⟩ := layout b h l
  obtain ⟨T,f,rr,u⟩ := sch.witnesses w b h l cl
  refine ⟨T.image f,?_,?_⟩
  · intro x g
    obtain ⟨i,m,rfl⟩ := mem_image.mp g
    exact (rr i m).center
  intro W j sp d
  obtain ⟨p,q⟩ := u (T.filter fun i => f i ∈ W)
  have one := l.routing b.toValid h (opposite p)
  rw [opposite_twice] at one
  refine ⟨I,_,_,b,l.inside _,one,l.routing b.toValid h p,
    Plan.left sch sub w b h l z' j sp rr d q,fun F v => q.right sch w v,?_⟩
  intro x v m
  apply b.unserved h l _ (z'.inside v)
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro y i
  obtain ⟨n,k⟩ := mem_marks.mp i
  exact m (mem_flex.mpr ⟨z'.inside v,y,n,(mem_sdiff.mp (b.low k)).2⟩)

omit [DecidableEq α] in
theorem View.right_sparse (t : View E G B D Z W K I R S)
    (sub : rows E G D Z ⊆ K) (h : Graph E G B D) (z' : Branches E G D Z)
    (sp : Sparse E G Z) : Strong E (zone E G S) 0 := by
  have v : Strong E (zone E G ((S \ ∅) \ ∅)) 0 := by
    apply t.best.residual h t.side (empty_subset _) (empty_subset _)
    intro C k _ _ c
    obtain ⟨x,i,y,j,b,d,g⟩ := sp.consecutive h c
    obtain ⟨F,u,l,_⟩ := z'.row k c i b j d g
    obtain ⟨z,m,w⟩ := t.right F (sub u)
    exact ⟨_,l m,w⟩
  simpa using v

omit [DecidableEq α] in
theorem Sparse.sub (sp : Sparse E G Z) (j : W ⊆ Z) : Sparse E G W :=
  fun _ i _ l => sp _ (j i) _ (j l)

end Sauer.Roots
