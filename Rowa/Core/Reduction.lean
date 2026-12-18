import Rowa.Core.Syntax

/-! Weak-head β-reduction. A function is exposed before its argument is substituted.
Reducing an argument in place can change a dependent result type. -/

namespace Rowa.Core

inductive Step : Term n → Term n → Prop where
  | beta : Step (.app (.lam a body) x) (body.instantiate x)
  | app : Step f g → Step (.app f x) (.app g x)

end Rowa.Core
