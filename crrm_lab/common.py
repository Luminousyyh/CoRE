"""Public paths. No access to training infrastructure."""
import hashlib
import json
from pathlib import Path
REPO = Path(__file__).resolve().parents[1]
TRM_ROOT = REPO / "third_party" / "TinyRecursiveModels"
def digest(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(",",":"),allow_nan=False).encode()).hexdigest()
