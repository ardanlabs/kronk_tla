# Homebrew keeps versioned JDKs off PATH. Select Java 25 for these scripts
# without changing the user's shell or registering a system-wide JDK.
if [[ $OSTYPE == darwin* ]] && command -v brew >/dev/null; then
  jdk="$(brew --prefix)/opt/openjdk@25/libexec/openjdk.jdk/Contents/Home"
  if [[ -x "$jdk/bin/java" ]]; then
    export JAVA_HOME="$jdk"
    export PATH="$JAVA_HOME/bin:$PATH"
  fi
fi
