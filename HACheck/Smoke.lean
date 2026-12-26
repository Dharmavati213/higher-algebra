/- Infrastructure regression only. This is not an item from Higher Algebra. -/
namespace HACheck.Smoke

def statement : Prop := ∀ {P Q : Prop}, P ∧ Q → Q ∧ P

theorem implementation {P Q : Prop} (h : P ∧ Q) : Q ∧ P :=
  ⟨h.2, h.1⟩

theorem correspondence : statement := @implementation

example : statement = (type_of% @implementation) := rfl

end HACheck.Smoke
