import problems.erdos_112.ElevenStatement

def main : IO Unit := do
  for m in Ramsey112.masksFromEleven do IO.println (toString m)
