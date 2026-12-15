COQDOCFLAGS:=\
  --external 'https://math-comp.github.io/math-comp/htmldoc/' mathcomp \
  --external '' Ord \
  --external '' Companion \
  --toc --toc-depth 2 --html --interpolate \
  --index indexpage --no-lib-name --parse-comments
export COQDOCFLAGS

.PHONY: all coq website clean extras

all: coq website

coq:
	$(MAKE) -C order
	$(MAKE) -C companion

extras:
	$(MAKE) -C extras
	$(MAKE) -C extras html
	mv extras/html/Extra.autosubst.html extras/html/Extra.sysf.html \
	  extras/html/Extra.companion_xm.html extras/html/Extra.companion_size.html website

website:
	$(MAKE) -C order html
	$(MAKE) -C companion html
	rm -rf website
	mv order/html website
	mv companion/html/* website

clean:
	$(MAKE) -C order clean
	$(MAKE) -C companion clean
	$(MAKE) -C extras clean
	rm -rf website
