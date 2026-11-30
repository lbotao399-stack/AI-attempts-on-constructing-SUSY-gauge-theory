// Reduced moments for an unmarked temporal link. All input/output spinors are unprojected.
struct LinkResponse {
    int x,y;
    std::array<std::array<C,4>,12> source{};
    std::array<std::array<C,12>,12> local{}, cross{};
    std::array<std::array<std::array<C,12>,4>,3> sink{};
    LinkResponse(const Lattice& grid,int spatial_site,int time)
        :x(grid.side*(spatial_site%(grid.volume/grid.side))+time),y(grid.neighbor[x][0]) {
        if(time<=0 || time>=grid.side-1 || (time>=grid.side/3-2 && time<=grid.side/3+1))
            throw std::runtime_error("Changed link meets a clover time");
    }
    C opposite(const Field& field,int row) const {
        return field[row<6 ? x : y][row];
    }
    void add_source(const Field& solution,int col) {
        for(int row=0;row<12;++row) source[row][col]=opposite(solution,row);
    }
    void complete(const Wilson& d,double tol,int limit,ward_cert::Certificate* certificate,const LinkResponse* other,TemporalColumns* columns=nullptr) {
        const auto& l=d.grid;
        for(int col=0;col<12;++col) {
            Field b(l.volume),solution(l.volume);
            b[col<6 ? y : x][col]=1;
            auto info=solve(d,b,solution,tol,limit);
            for(int row=0;row<12;++row) local[row][col]=opposite(solution,row);
            if(columns) columns->extract(solution,col);
            if(other) for(int row=0;row<12;++row) cross[row][col]=other->opposite(solution,row);
            if(certificate) {
                double error=certificate->unit_column_error(l,col<6 ? y : x,col,solution);
                if(std::getenv("WARD_BOND_SINK_CERT")) {
                    std::cout<<"bond_sink_upper "<<col<<std::hexfloat;
                    for(double bound:certificate->sink_bounds(l,solution)) std::cout<<" "<<bound;
                    std::cout<<std::defaultfloat<<"\n";
                }
                std::cout<<"bond_column_error "<<col<<" "<<std::hexfloat<<error<<std::defaultfloat<<"\n";
            }
            for(int channel=0;channel<3;++channel) {
                double re[4]={},im[4]={};
                #pragma omp parallel for reduction(+:re[:4],im[:4]) schedule(static)
                for(int space=0;space<l.volume/l.side;++space) {
                    for(int shift=(channel?-1:0);shift<=(channel?1:0);shift+=2) {
                        int site=space*l.side+l.side/3+shift;
                        double weight=channel ? 0.5*shift : 1.0;
                        auto leaves=field_strength(l,site);
                        for(int spin=0;spin<4;++spin) {
                            C value=0;
                            for(int s=0;s<4;++s) for(int c=0;c<3;++c)
                                value-=weight*curvature_entry(spin,s,c,channel,leaves)*solution[site][3*s+c];
                            re[spin]+=value.real(); im[spin]+=value.imag();
                        }
                    }
                }
                for(int spin=0;spin<4;++spin) sink[channel][spin][col]={re[spin],im[spin]};
            }
            std::cout<<"bond_solve "<<col<<" "<<info.iterations<<" "<<info.residual<<std::endl;
        }
        auto q=l.link[x][0],st=l.staple(x,0);
        std::cout<<"bond "<<x<<" "<<q.w<<" "<<q.x<<" "<<q.y<<" "<<q.z<<" "
                 <<st.w<<" "<<st.x<<" "<<st.y<<" "<<st.z<<"\n";
        auto emit=[](const char* name,const auto& matrix) {
            std::cout<<name;
            for(const auto& row:matrix) for(C z:row) std::cout<<" "<<z.real()<<" "<<z.imag();
            std::cout<<"\n";
        };
        emit("bond_source",source); emit("bond_local",local);
        if(other) emit("bond_other_rows",cross);
        for(const auto& channel:sink) emit("bond_sink",channel);
        std::cout.flush();
    }
};
