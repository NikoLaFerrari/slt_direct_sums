from pathlib import Path
Path('project/sharp_ds_products.tex').write_text(''.join(Path('sharp'+i+'.tex').read_text()for i in '12345'))

