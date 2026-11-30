// Optional electric and magnetic source/sink readouts on the same Wilson field.
struct ProjectedPlanes {
    struct Entry {
        C value{};
        double residual_factor = 0;
        ward_cert::Complex enclosure{};
    };
    int first_shift;
    // Measured lag, external spin, sink plane group, source plane group.
    using SpinPlanes = std::array<std::array<std::array<Entry,2>,2>,2>;
    std::vector<SpinPlanes> entries;

    ProjectedPlanes(int side,bool all_times)
        :first_shift(all_times ? -side/3 : -1), entries(all_times ? side : 3) {}

    static C electric(int row, int col, int color, const std::array<Quaternion,6>& leaves) {
        C temporal_current = curvature_entry(row,col,color,1,leaves);
        return row < 2 ? temporal_current : -temporal_current;
    }

    void add(const Wilson& d, int col, const Field& full, const Solve& full_solve,
             Field& rhs, double tol, int limit, const ward_cert::Certificate* cert) {
        const Lattice& grid = d.grid;
        const int spatial_volume = grid.volume / grid.side;
        // The original spatial source average lives on the time-zero sheet.
        #pragma omp parallel for schedule(static)
        for (int site=0; site<grid.volume; site+=grid.side) {
            auto leaves = field_strength(grid,site);
            for (int spin=0; spin<4; ++spin) for (int color=0; color<3; ++color)
                rhs[site][3*spin+color] = electric(spin,col,color,leaves)/double(spatial_volume);
        }
        Field electric_solution(grid.volume);
        Solve electric_solve = solve(d,rhs,electric_solution,tol,limit);
        std::cout << "plane_solve " << d.mass << ' ' << col << ' ' << electric_solve.iterations
                  << ' ' << electric_solve.residual << ' ' << electric_solve.source_norm << std::endl;
        const int spin_block = col < 2 ? 0 : 1;
        if (cert) {
            const auto bounds = cert->projected_column(grid,col,full,electric_solution,
                                                       first_shift,static_cast<int>(entries.size()));
            for (std::size_t lag=0; lag<entries.size(); ++lag) for (int sink=0; sink<2; ++sink)
                for (int source=0; source<2; ++source) {
                    auto& box = entries[lag][spin_block][sink][source].enclosure;
                    box = box + bounds[lag][sink][source];
                }
        }
        // The minus external spin carries the coherent-adjoint sign.
        const int sigma = col < 2 ? 1 : -1;
        for (std::size_t lag=0; lag<entries.size(); ++lag) for (int sink=0; sink<2; ++sink) {
            double electric_real=0, electric_imag=0, magnetic_real=0, magnetic_imag=0, sink_square=0;
            #pragma omp parallel for reduction(+:electric_real,electric_imag,magnetic_real,magnetic_imag,sink_square) schedule(static)
            for (int space=0; space<spatial_volume; ++space) {
                int site = space*grid.side + grid.side/3 + first_shift + static_cast<int>(lag);
                auto leaves = field_strength(grid,site);
                for (int spin=0; spin<4; ++spin) for (int color=0; color<3; ++color) {
                    const int i = 3*spin + color;
                    C row = electric(col,spin,color,leaves);
                    if (sink==1) row = curvature_entry(col,spin,color,0,leaves)-row;
                    const C ef = electric_solution[site][i];
                    const C from_electric = -double(sigma)*row*ef;
                    const C from_magnetic = -double(sigma)*row*(full[site][i]-ef);
                    electric_real += from_electric.real();
                    electric_imag += from_electric.imag();
                    magnetic_real += from_magnetic.real();
                    magnetic_imag += from_magnetic.imag();
                    sink_square += std::norm(row);
                }
            }
            auto& pair = entries[lag][spin_block][sink];
            pair[0].value += C(electric_real,electric_imag);
            pair[1].value += C(magnetic_real,magnetic_imag);
            const double sink_norm = std::sqrt(sink_square);
            pair[0].residual_factor += sink_norm*electric_solve.residual;
            pair[1].residual_factor += sink_norm*(electric_solve.residual+full_solve.residual);
        }
    }

    void print(double mass, bool certified) const {
        const char* planes[] = {"E","B"};
        for (int spin=0; spin<2; ++spin) for (std::size_t lag=0; lag<entries.size(); ++lag)
            for (int sink=0; sink<2; ++sink) for (int source=0; source<2; ++source) {
                const int shift=first_shift+static_cast<int>(lag);
                const Entry& entry = entries[lag][spin][sink][source];
                if (!std::isfinite(entry.value.real()) || !std::isfinite(entry.value.imag()) ||
                    !std::isfinite(entry.residual_factor))
                    throw std::runtime_error("Nonfinite projected plane entry");
                std::cout << "plane_gram " << mass << ' ' << shift << ' ' << (spin==0 ? 1 : -1)
                          << ' ' << planes[sink] << ' ' << planes[source] << ' ' << entry.value.real()
                          << ' ' << entry.value.imag() << ' ' << entry.residual_factor << std::endl;
                if (certified) {
                    const auto box=entry.enclosure;
                    if (!(std::isfinite(box.re.lo) && std::isfinite(box.re.hi) &&
                          std::isfinite(box.im.lo) && std::isfinite(box.im.hi)))
                        throw std::runtime_error("Nonfinite projected enclosure");
                    std::cout << "cert_plane_gram " << mass << ' ' << shift << ' ' << (spin==0 ? 1 : -1)
                              << ' ' << planes[sink] << ' ' << planes[source] << std::hexfloat
                              << ' ' << box.re.lo << ' ' << box.re.hi << ' ' << box.im.lo << ' ' << box.im.hi
                              << std::defaultfloat << std::endl;
                }
            }
    }
};
