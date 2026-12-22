.PHONY: install
install:
	@command -v brew >/dev/null || { echo 'Install Homebrew first: https://brew.sh' >&2; exit 1; }
	@brew list --versions openjdk@25 >/dev/null || brew install openjdk@25
	./check.sh --install
	./apalache.sh --install
