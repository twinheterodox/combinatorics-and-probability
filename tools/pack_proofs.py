"""Bundle the verification files with reproducible names and timestamps."""

import os
import sys
import time
from pathlib import Path
from shutil import copyfileobj
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile, ZipInfo


def main():
    destination = Path(sys.argv[1])
    timestamp = int(os.environ["SOURCE_DATE_EPOCH"])
    with ZipFile(destination, "w") as archive:
        for path in sorted(map(Path, sys.argv[2:])):
            entry = ZipInfo(path.as_posix(), time.gmtime(timestamp)[:6])
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            entry.compress_type = ZIP_STORED if path.suffix == ".gz" else ZIP_DEFLATED
            with path.open("rb") as source, archive.open(entry, "w") as target:
                copyfileobj(source, target)


if __name__ == "__main__":
    main()
