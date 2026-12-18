"""Execute all published checks and compare the transcript with expected.txt."""
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
PROGRAMS=('check_patterns','check_series','check_five','check_by_interpolation',
          'check_late','check_example','verify','replay')

def run():
    if not __debug__:
        raise RuntimeError("Run without -O")
    parts=[]
    for name in PROGRAMS:
        result=subprocess.run([sys.executable,'-B',name+'.py'],cwd=HERE,
                              stdout=subprocess.PIPE,text=True,check=True)
        section='-- '+name+'.py --\n'+result.stdout
        parts.append(section)
        print(section,end='',flush=True)
    reference=HERE/'expected.txt'
    if reference.read_text()!=''.join(parts):
        raise SystemExit('Check output differs from expected.txt')

if __name__=='__main__':
    run()
