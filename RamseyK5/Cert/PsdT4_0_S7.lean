module

public import RamseyK5.Cert.PsdT4_0
public import RamseyK5.Cert.PsdT4_0_S5

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_0_psd_s7 : checkKroneckerPsdSlice 72 38 2131141577 72 1180591620717411303424 8 272 238 34 b4_0_fwd b4_0_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
