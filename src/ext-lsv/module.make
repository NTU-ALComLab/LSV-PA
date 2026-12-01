SRC += \
    src/ext-lsv/lsvCmd.cpp \
    src/ext-lsv/lsvKlFlex.cpp

src/ext-lsv/lsvCmd.o src/ext-lsv/lsvKlFlex.o: OPTFLAGS := -O3
