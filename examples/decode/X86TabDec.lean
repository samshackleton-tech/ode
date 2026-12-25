import InLean
import X86TabData

/-!
What the contract of `x86_decode_one` says. `decOne` is the last of its 24 definitions; `X86Tab.lean` shows that it finds the row of `x86.tab` that the bytes belong to.
-/

namespace X86Tab

/-- The answer of the decoder: which row, which way to write it, what the processor must have, and how many bytes. -/
def packRes (rid wid need n : Nat) : Nat :=
  rid * 65536 + wid * 256 + need * 16 + n

definitions_of (include_str "orders/yqllalncgakvhqkyz2i52bszza36fqxsbp456ce4qxjxoshknnia.acc")
  "f3 isNopTail9 f4 packRes f2 decLit66 f1 decLit f11 rdU32LE f10 parseDisp f9 parseMem f8 decLegM1P66 f12 decLegM1P0 f13 decLegM23 f14 decLegNomod f15 decLegW0M0 f16 decLegW1Mem f17 decLegW1Reg f7 decLegacyAfterRex f6 decLegacyAfterPp f5 decLegacy f19 decVexReg f20 decVexMem f18 decVex f22 decEvexReg f23 decEvexMem f21 decEvex f0 decOne"

end X86Tab
