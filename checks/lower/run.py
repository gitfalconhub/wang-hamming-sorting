"""Serial certificate replay. Run from the repository root with Python 3.9+."""
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

src=Path(__file__).resolve().parent
if not __debug__ or os.getenv("PYTHONOPTIMIZE"):
    raise SystemExit("Enable Python assertions")
def run(*args,**kw):
    subprocess.run(args,cwd=src,check=True,**kw)

with TemporaryDirectory() as tmp:
    work=Path(tmp)
    for stem in ['slot_sweep','lower_marked_runs']:
        run(os.environ.get('CXX','clang++'),'-std=c++17','-O3','-Wall','-Wextra','-Werror',
            '-pedantic',stem+'.cpp','-o',work/stem)
    for order in ['1010','101','010','10','1','0']:
        with (work/(order+'.txt')).open('w') as f:
            run(work/'slot_sweep',order,stdout=f)
    run(sys.executable,'-B','ordinary.py',work)
    with (work/'records.txt').open('w') as f:
        run(work/'lower_marked_runs','--records',stdout=f)
    with (work/'records.txt').open() as f:
        run(sys.executable,'-B','lower-shell-crosscheck.py',stdin=f)
    print('All lower-radius certificates and independent comparisons passed.')
