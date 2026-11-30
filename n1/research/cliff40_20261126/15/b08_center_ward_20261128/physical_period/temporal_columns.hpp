// Compressions of one twelve-column solve at multiple unmarked temporal links.
struct TemporalColumns {
    using Block=std::array<std::array<C,12>,12>;
    std::vector<int> sites;
    std::vector<Block> matrices;
    int column;
    TemporalColumns(const Lattice& grid,int space,int selected):column(selected) {
        int n=grid.side;
        for(int line=0;line<4;++line) {
            int place=space;
            if(line) {
                int stride=line==1 ? 1 : (line==2 ? n : n*n);
                int index=space/stride%n;
                place+=(((index+n/2)%n)-index)*stride;
            }
            for(int time=2;time<n-1;time+=2)
                if(time<n/3-2 || time>n/3+1) sites.push_back(place*n+time);
        }
        if(n<9 || column<0 || size_t(column)>=sites.size())
            throw std::runtime_error("Invalid unmarked temporal column");
        matrices.resize(sites.size());
    }
    void extract(const Field& solution,int col) {
        for(size_t i=0;i<sites.size();++i) for(int row=0;row<12;++row)
            matrices[i][row][col]=solution[sites[i]+(row>=6)][row];
    }
    static double norm_upper(const Block& matrix) {
        using namespace ward_cert;
        if(!environment_ok()) throw std::runtime_error("Invalid Gram arithmetic");
        double largest=0;
        for(int i=0;i<12;++i) {
            double total=0;
            for(int j=0;j<12;++j) {
                Complex inner{};
                for(const auto& row:matrix) {
                    Interval a(row[i].real()),b(row[i].imag()),c(row[j].real()),d(row[j].imag());
                    inner=inner+Complex{a*c+b*d,a*d-b*c};
                }
                total=up(total+up(std::sqrt(norm_squared_upper(inner))));
            }
            largest=std::max(largest,total);
        }
        return up(std::sqrt(largest));
    }
    void print() const {
        for(size_t i=0;i<sites.size();++i)
            std::cout<<"column_block "<<sites[column]<<" "<<sites[i]<<" "
                     <<std::hexfloat<<norm_upper(matrices[i])<<std::defaultfloat<<"\n";
    }
};
