set -x -e

rm -rf _out html KernelHomManual.lean
lake exe manual
mkdir -p html/manual
mv _out/html-multi/* html/manual/
rm -rf _out
mkdir -p html/manual/static
cp verso_static_files/* html/manual/static

# The pages of the manual used to be served at the root of the site. Their former addresses
# redirect to the manual.
for page in html/manual/*/index.html; do
  name=$(basename "$(dirname "$page")")
  mkdir -p "html/$name"
  cat > "html/$name/index.html" <<EOF
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>Kernel-Hom manual</title>
<link rel="canonical" href="../manual/$name/">
<meta http-equiv="refresh" content="0; url=../manual/$name/">
<script>location.replace("../manual/$name/" + location.search + location.hash);</script>
</head>
<body><a href="../manual/$name/">This page has moved to the manual.</a></body>
</html>
EOF
done

# Home page of the project, at the root of the site.
cp -r demo/. html/
