import Box85

namespace Box85
def InstanceFailure : Prop := Exact ink ∧ Free ink ∧ ¬ Representable ink
def Failure : Prop := ¬ Claim

example : InstanceFailure := witness
example : Failure := refutation
end Box85
