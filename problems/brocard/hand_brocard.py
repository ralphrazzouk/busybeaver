import os, subprocess, sys

# Archive only: reproduces the withdrawn 50-state design and its Lean-proved overshoot defect. Use hand_brocard51.py for the verified repair.
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.exit(subprocess.call([sys.executable, os.path.join(ROOT, "tools", "hand.py"), "brocard"], cwd=ROOT))
