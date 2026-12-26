from pathlib import Path
f=Path('family5.cpp').read_text().replace('M x=strtoul(argv[i],nullptr,10);','M x=strtoul(argv[i],nullptr,10); if(x!=16383 && x!=1013631)continue;')
Path('famall.cpp').write_text(f)
